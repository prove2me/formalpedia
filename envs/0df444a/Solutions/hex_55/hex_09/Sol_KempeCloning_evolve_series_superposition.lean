-- Prove2me | solution 1 for KempeCloning.evolve_series_superposition
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-04T16:09:13.622022+00:00
-- url     : https://prove2.me/submissions/191ab6d6-6ce1-4b60-ac5c-548f88f38f35

import Definitions.hex_15.hex_47.Def_KempeCloning_evolve
import Definitions.hex_46.hex_db.Def_KempeCloning_initState
import Definitions.hex_2a.hex_53.Def_KempeCloning_cloneState
import Theorems.hex_08.hex_ce.Thm_KempeCloning_sector_invariant
import Theorems.hex_d3.hex_f1.Thm_KempeCloning_initState_eq_cloneState_zero
import Theorems.hex_2f.hex_bc.Thm_KempeCloning_ham_mem_span

open KempeCloning

private lemma sectorIndex_injective (m N : ℕ) : Function.Injective (sectorIndex m N) := by
  intro q1 q2 h
  have h1 : q1.1.1.val = q2.1.1.val := by
    have := congr_fun h Mode.a2
    simpa [sectorIndex, occ] using this
  have h2 : q1.1.2.val = q2.1.2.val := by
    have := congr_fun h Mode.b2
    simpa [sectorIndex, occ] using this
  ext
  · exact h1
  · exact h2

private noncomputable def embed (m N : ℕ) : (Sector N → ℂ) →ₗ[ℂ] FockVec :=
  { toFun := fun v => ∑ q : Sector N, v q • Finsupp.single (sectorIndex m N q) 1
    map_add' := fun u v => by
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    map_smul' := fun c v => by
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }

private lemma embed_apply_sectorIndex (m N : ℕ) (v : Sector N → ℂ) (r : Sector N) :
    embed m N v (sectorIndex m N r) = v r := by
  simp only [embed, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single r]
  · simp
  · intro q _ hqr
    have hne : sectorIndex m N q ≠ sectorIndex m N r := fun h => hqr (sectorIndex_injective m N h)
    simp [hne]
  · intro hr
    exact absurd (Finset.mem_univ r) hr

private lemma embed_apply_not_mem (m N : ℕ) (v : Sector N → ℂ) (n : FockIndex)
    (hn : n ∉ Set.range (sectorIndex m N)) :
    embed m N v n = 0 := by
  simp only [embed, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_eq_zero
  intro q _
  have hne : sectorIndex m N q ≠ n := fun h => hn ⟨q, h⟩
  simp [hne]

private lemma embed_single_zero (m N : ℕ) :
    embed m N (Pi.single (⟨(0, 0), by simp⟩ : Sector N) 1) = initState m N := by
  simp only [embed, LinearMap.coe_mk, AddHom.coe_mk, initState]
  rw [Finset.sum_eq_single (⟨(0, 0), by simp⟩ : Sector N)]
  · simp only [Pi.single_eq_same, one_smul]
    congr 1
  · intro q _ hq
    simp [Pi.single_eq_of_ne hq]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma ham_embed (γ : ℝ) (m N : ℕ) (v : Sector N → ℂ) :
    ham γ (embed m N v) = embed m N ((hamSector γ m N).mulVec v) := by
  have hbasis : ∀ q : Sector N,
      ham γ (Finsupp.single (sectorIndex m N q) 1) =
        ∑ r : Sector N, hamSector γ m N r q • Finsupp.single (sectorIndex m N r) 1 := by
    intro q
    ext n
    by_cases hn : n ∈ Set.range (sectorIndex m N)
    · rcases hn with ⟨r, rfl⟩
      have hR := embed_apply_sectorIndex m N (fun r' => hamSector γ m N r' q) r
      simpa [embed, hamSector] using hR.symm
    · have hR := embed_apply_not_mem m N (fun r' => hamSector γ m N r' q) n hn
      have hL : ham γ (Finsupp.single (sectorIndex m N q) 1) n = 0 := by
        by_contra hne
        exact hn (sector_invariant γ m N q n (Finsupp.mem_support_iff.mpr hne))
      simpa [embed] using hL.trans hR.symm
  simp only [embed, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul]
  simp_rw [hbasis, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  simp only [Matrix.mulVec, dotProduct, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro q _
  ring_nf

private lemma ham_pow_initState (γ : ℝ) (m N p : ℕ) :
    (ham γ ^ p) (initState m N) =
      embed m N (((hamSector γ m N) ^ p).mulVec (Pi.single (⟨(0, 0), by simp⟩ : Sector N) 1)) := by
  induction p with
  | zero =>
    rw [pow_zero, Module.End.one_apply, pow_zero, Matrix.one_mulVec, embed_single_zero]
  | succ p ih =>
    rw [pow_succ', Module.End.mul_apply, ih, ham_embed, Matrix.mulVec_mulVec, pow_succ']

private lemma matrix_pow_norm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (p : ℕ) (r c : ι) :
    ‖(A ^ p) r c‖ ≤ (1 + ∑ i : ι, ∑ j : ι, ‖A i j‖) ^ p := by
  set M : ℝ := 1 + ∑ i : ι, ∑ j : ι, ‖A i j‖
  have hM0 : 0 ≤ M := by
    have : 0 ≤ ∑ i : ι, ∑ j : ι, ‖A i j‖ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  induction p generalizing r c with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.one_apply]
    split_ifs <;> simp
  | succ p ih =>
    rw [pow_succ', Matrix.mul_apply, pow_succ']
    calc
      ‖∑ k : ι, A r k * (A ^ p) k c‖
        ≤ ∑ k : ι, ‖A r k * (A ^ p) k c‖ := norm_sum_le _ _
      _ = ∑ k : ι, ‖A r k‖ * ‖(A ^ p) k c‖ := by simp_rw [norm_mul]
      _ ≤ ∑ k : ι, ‖A r k‖ * M ^ p :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (ih k c) (norm_nonneg _)
      _ = (∑ k : ι, ‖A r k‖) * M ^ p := (Finset.sum_mul _ _ _).symm
      _ ≤ M * M ^ p := by
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg hM0 p)
          have hrow : ∑ k : ι, ‖A r k‖ ≤ ∑ i : ι, ∑ j : ι, ‖A i j‖ :=
            Finset.single_le_sum (f := fun i => ∑ j : ι, ‖A i j‖)
              (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ r)
          linarith

private lemma hasSum_exp_matrix (γ t : ℝ) (m N : ℕ) :
    HasSum
      (fun p : ℕ =>
        (((-(Complex.I * (t : ℂ))) ^ p / (p.factorial : ℂ)) •
          ((hamSector γ m N) ^ p)))
      (NormedSpace.exp ((-(Complex.I * (t : ℂ))) • hamSector γ m N)) := by
  let A : Matrix (Sector N) (Sector N) ℂ := (-(Complex.I * (t : ℂ))) • hamSector γ m N
  have hs : Summable (fun p : ℕ => (p.factorial : ℂ)⁻¹ • A ^ p) := by
    have hcoord : ∀ r c : Sector N,
        Summable (fun p : ℕ => ((p.factorial : ℂ)⁻¹ • A ^ p) r c) := by
      intro r c
      set M : ℝ := 1 + ∑ i : Sector N, ∑ j : Sector N, ‖A i j‖
      refine Summable.of_norm_bounded (g := fun p : ℕ => M ^ p / (p.factorial : ℝ))
        (Real.summable_pow_div_factorial M) fun p => ?_
      change ‖((p.factorial : ℂ)⁻¹) * (A ^ p) r c‖ ≤ M ^ p / (p.factorial : ℝ)
      rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (matrix_pow_norm_le A p r c) (by positivity)
    exact Pi.summable.mpr fun r => Pi.summable.mpr fun c => hcoord r c
  have hsum : HasSum (fun p : ℕ => (p.factorial : ℂ)⁻¹ • A ^ p) (NormedSpace.exp A) := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    exact hs.hasSum
  refine hsum.congr_fun fun p => ?_
  dsimp only [A]
  rw [smul_pow, smul_smul, div_eq_inv_mul]

theorem solution (γ t : ℝ) (m N : ℕ) :
    (∀ n : FockIndex,
      HasSum
        (fun p : ℕ =>
          ((-(Complex.I * (t : ℂ))) ^ p / (p.factorial : ℂ)) *
            ((ham γ ^ p) (initState m N)) n)
        ((evolve γ m N t) n)) ∧
    (∀ p : ℕ,
      (ham γ ^ p) (initState m N) ∈
        Submodule.span ℂ (Set.range fun l : Fin (N + 1) => cloneState m N l)) ∧
    evolve γ m N t ∈
      Submodule.span ℂ (Set.range fun l : Fin (N + 1) => cloneState m N l) := by
  let q0 : Sector N := ⟨(0, 0), by simp⟩
  let e0 : Sector N → ℂ := Pi.single q0 1
  let S : Submodule ℂ FockVec :=
    Submodule.span ℂ (Set.range fun l : Fin (N + 1) => cloneState m N l)
  have hpart2 : ∀ p : ℕ, (ham γ ^ p) (initState m N) ∈ S := by
    intro p
    induction p with
    | zero =>
      simp only [pow_zero, Module.End.one_apply, initState_eq_cloneState_zero]
      exact Submodule.subset_span ⟨⟨0, Nat.succ_pos N⟩, rfl⟩
    | succ p ih =>
      rw [pow_succ', Module.End.mul_apply]
      exact ham_mem_span γ m N _ ih
  have hexp_vec : HasSum
      (fun p : ℕ =>
        ((-(Complex.I * (t : ℂ))) ^ p / (p.factorial : ℂ)) •
          (((hamSector γ m N) ^ p).mulVec e0))
      ((NormedSpace.exp ((-(Complex.I * (t : ℂ))) • hamSector γ m N)).mulVec e0) := by
    have hM := hasSum_exp_matrix γ t m N
    let mulE0 : Matrix (Sector N) (Sector N) ℂ →+ (Sector N → ℂ) :=
      { toFun := fun X => X.mulVec e0
        map_zero' := Matrix.zero_mulVec e0
        map_add' := fun X Y => Matrix.add_mulVec X Y e0 }
    have hcont : Continuous mulE0 := by
      rw [continuous_pi_iff]
      intro r
      change Continuous fun X : Matrix (Sector N) (Sector N) ℂ => ∑ q : Sector N, X r q * e0 q
      refine continuous_finsetSum _ fun q _ => ?_
      have h1 : Continuous fun X : Matrix (Sector N) (Sector N) ℂ => X r := continuous_apply r
      have h2 : Continuous fun X : Matrix (Sector N) (Sector N) ℂ => X r q :=
        (continuous_apply q).comp h1
      exact h2.mul continuous_const
    have hmul : HasSum
        (fun p : ℕ =>
          ((((-(Complex.I * (t : ℂ))) ^ p / (p.factorial : ℂ)) •
            ((hamSector γ m N) ^ p)).mulVec e0))
        ((NormedSpace.exp ((-(Complex.I * (t : ℂ))) • hamSector γ m N)).mulVec e0) :=
      hM.map mulE0 hcont
    refine hmul.congr_fun fun p => ?_
    funext r
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  have hpart1 : ∀ n : FockIndex,
      HasSum
        (fun p : ℕ =>
          ((-(Complex.I * (t : ℂ))) ^ p / (p.factorial : ℂ)) *
            ((ham γ ^ p) (initState m N)) n)
        ((evolve γ m N t) n) := by
    intro n
    have hev : evolve γ m N t =
        embed m N ((NormedSpace.exp ((-(Complex.I * (t : ℂ))) • hamSector γ m N)).mulVec e0) := rfl
    rw [hev]
    by_cases hn : n ∈ Set.range (sectorIndex m N)
    · rcases hn with ⟨r, rfl⟩
      rw [embed_apply_sectorIndex]
      have hcoord : HasSum
          (fun p : ℕ =>
            (((-(Complex.I * (t : ℂ))) ^ p / (p.factorial : ℂ)) •
              (((hamSector γ m N) ^ p).mulVec e0)) r)
          (((NormedSpace.exp ((-(Complex.I * (t : ℂ))) • hamSector γ m N)).mulVec e0) r) :=
        hexp_vec.map (Pi.evalAddMonoidHom (fun _ : Sector N => ℂ) r) (continuous_apply r)
      refine hcoord.congr_fun fun p => ?_
      rw [ham_pow_initState, embed_apply_sectorIndex]
      rfl
    · rw [embed_apply_not_mem m N _ n hn]
      have hzero : (fun p : ℕ =>
          ((-(Complex.I * (t : ℂ))) ^ p / (p.factorial : ℂ)) *
            ((ham γ ^ p) (initState m N)) n) = fun _ => 0 := by
        funext p
        rw [ham_pow_initState, embed_apply_not_mem m N _ n hn, mul_zero]
      rw [hzero]
      exact hasSum_zero
  have hpart3 : evolve γ m N t ∈ S := by
    let S_sec : Submodule ℂ (Sector N → ℂ) := S.comap (embed m N)
    have hclosed : IsClosed (S_sec : Set (Sector N → ℂ)) :=
      Submodule.closed_of_finiteDimensional S_sec
    have hmem_term : ∀ p : ℕ,
        ((-(Complex.I * (t : ℂ))) ^ p / (p.factorial : ℂ)) •
          (((hamSector γ m N) ^ p).mulVec e0) ∈ S_sec := by
      intro p
      apply S_sec.smul_mem
      show embed m N (((hamSector γ m N) ^ p).mulVec e0) ∈ S
      rw [← ham_pow_initState]
      exact hpart2 p
    have hmem_sum : ∀ s : Finset ℕ,
        ∑ p ∈ s,
          ((-(Complex.I * (t : ℂ))) ^ p / (p.factorial : ℂ)) •
            (((hamSector γ m N) ^ p).mulVec e0) ∈ (S_sec : Set (Sector N → ℂ)) := fun s =>
      S_sec.sum_mem fun p _ => hmem_term p
    have hlim : (NormedSpace.exp ((-(Complex.I * (t : ℂ))) • hamSector γ m N)).mulVec e0 ∈
        (S_sec : Set (Sector N → ℂ)) :=
      hclosed.mem_of_tendsto hexp_vec (Filter.Eventually.of_forall hmem_sum)
    exact hlim
  exact ⟨hpart1, hpart2, hpart3⟩
