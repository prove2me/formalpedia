-- Prove2me | solution 1 for GaussFlowTest.theorem_II_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T10:32:42.052782+00:00
-- url     : https://prove2.me/submissions/a4650ca4-26a5-488e-a998-5783a6087dfe
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_1d.hex_1d.Def_GaussFlowTest_Boson
import Definitions.hex_6f.hex_64.Def_GaussFlowTest_Fermion
import Definitions.hex_fe.hex_c3.Def_GaussFlowTest_Testers
import Definitions.hex_a3.hex_0c.Def_GaussTesting_BlockTester
import Theorems.hex_75.hex_12.Thm_GaussFlowTest_theorem_E_6
import Theorems.hex_75.hex_d1.Thm_GaussFlowTest_theorem_F_12
import Theorems.hex_a2.hex_2e.Thm_GaussFlowTest_proposition_C_1

namespace W3II1

open GaussFlowTest GaussTesting FermiCap.Gaussian
open scoped Matrix

theorem Uq_le_one (q : ℕ) {x : ℝ} (h1 : x ≤ 1) : Uq q x ≤ 1 := by
  unfold Uq
  have := pow_nonneg (by linarith : (0 : ℝ) ≤ 1 - x) q
  linarith

theorem ellK_mono {κ : ℝ} (hκ : 0 ≤ κ) {x y : ℝ} (hxy : x ≤ y) : ellK κ x ≤ ellK κ y := by
  unfold ellK
  split_ifs with h1 h2 h2
  · have : 0 ≤ κ * ((y - x) * (1 - x - y)) :=
      mul_nonneg hκ (mul_nonneg (by linarith) (by linarith))
    nlinarith
  · nlinarith [mul_nonneg hκ (sq_nonneg (2 * x - 1))]
  · linarith
  · exact le_rfl

theorem distTo_nonneg {α : Type*} (ψ : Ell2 α) (C : Set (Ell2 α)) : 0 ≤ distTo ψ C := by
  unfold distTo
  apply Real.sInf_nonneg
  rintro _ ⟨g, _, rfl⟩
  exact Real.sqrt_nonneg _

theorem distTo_le_one {α : Type*} (ψ : Ell2 α) (C : Set (Ell2 α)) : distTo ψ C ≤ 1 := by
  unfold distTo
  by_cases h : (pdist ψ '' C).Nonempty
  · obtain ⟨_, ⟨g, hg, rfl⟩⟩ := h
    have hbdd : BddBelow (pdist ψ '' C) := ⟨0, by
      rintro _ ⟨g', _, rfl⟩
      exact Real.sqrt_nonneg _⟩
    refine (csInf_le hbdd ⟨g, hg, rfl⟩).trans ?_
    unfold pdist
    rw [Real.sqrt_le_one]
    nlinarith [norm_nonneg (inner ℂ g ψ)]
  · rw [Set.not_nonempty_iff_eq_empty.1 h, Real.sInf_empty]
    norm_num

theorem distTo_self {α : Type*} (T : Set (Ell2 α)) (g : Ell2 α) (hg : g ∈ T) (hg1 : ‖g‖ = 1) :
    distTo g T = 0 := by
  apply le_antisymm _ (distTo_nonneg g T)
  have hbdd : BddBelow (pdist g '' T) := ⟨0, by
    rintro _ ⟨g', _, rfl⟩
    exact Real.sqrt_nonneg _⟩
  refine (csInf_le hbdd ⟨g, hg, rfl⟩).trans (le_of_eq ?_)
  unfold pdist
  rw [inner_self_eq_norm_sq_to_K, hg1]
  simp

/-- the projector is an effect -/
theorem proj_pos {α : Type*} (K : ClosedSubmodule ℂ (Ell2 α)) : (proj K).IsPositive := by
  rw [ContinuousLinearMap.isPositive_def']
  exact ⟨isSelfAdjoint_starProjection _, fun x => Submodule.re_inner_starProjection_nonneg _ x⟩

theorem one_sub_proj_pos {α : Type*} (K : ClosedSubmodule ℂ (Ell2 α)) : (1 - proj K).IsPositive := by
  unfold proj
  rw [← Submodule.starProjection_orthogonal', ContinuousLinearMap.isPositive_def']
  exact ⟨isSelfAdjoint_starProjection _, fun x => Submodule.re_inner_starProjection_nonneg _ x⟩

/-- the block tester: measure `P_K` on `M` blocks, accept iff every block accepts -/
noncomputable def mkTester {ι : Type*} {k : ℕ} (K : ClosedSubmodule ℂ (Ell2 (Fin k → ι)))
    (M : ℕ) : BlockTester ι k where
  rounds := M
  E := proj K
  E_nonneg := proj_pos K
  E_le_one := one_sub_proj_pos K
  accept := fun s => decide (∀ i, s i = true)

theorem mkTester_rounds {ι : Type*} {k : ℕ} (K : ClosedSubmodule ℂ (Ell2 (Fin k → ι))) (M : ℕ) :
    (mkTester K M).rounds = M := rfl

theorem mkTester_acceptProb {ι : Type*} {k : ℕ} (K : ClosedSubmodule ℂ (Ell2 (Fin k → ι)))
    (M : ℕ) (ψ : Ell2 ι) : (mkTester K M).acceptProb ψ = (1 - rejProb K ψ) ^ M := by
  unfold BlockTester.acceptProb
  rw [Finset.sum_eq_single (fun _ => true)]
  · simp [mkTester, BlockTester.roundAccept, rejProb]
    exact congrArg _ (Finset.card_fin M)
  · intro s _ hs
    have : ¬ (∀ i, s i = true) := fun h => hs (funext h)
    rw [if_neg]
    simpa [mkTester] using this
  · intro h
    exact absurd (Finset.mem_univ _) h

/-! unitarity of the fermionic Gaussian unitaries -/

theorem pauliString_herm {n : ℕ} (σ : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (h : ∀ k, (σ k).IsHermitian) : (pauliString σ).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, pauliString, star_prod]
  refine Finset.prod_congr rfl (fun k _ => ?_)
  have := congrFun (congrFun (h k) (x k)) (y k)
  rw [Matrix.conjTranspose_apply] at this
  exact this

theorem pauliX_herm : pauliX.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX]

theorem pauliY_herm : pauliY.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY]

theorem pauliZ_herm : pauliZ.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ]

theorem majorana_herm (n : ℕ) (p : Fin (2 * n)) : (majorana n p).IsHermitian := by
  apply pauliString_herm
  intro k
  split_ifs
  · exact pauliZ_herm
  · exact pauliX_herm
  · exact pauliY_herm
  · exact Matrix.isHermitian_one

theorem quadGen_skew (n : ℕ) (h : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (hh : h.transpose = -h) :
    (quadGen n h)ᴴ = -(quadGen n h) := by
  unfold quadGen
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    (majorana_herm n _).eq, Complex.star_def, Complex.conj_ofReal]
  rw [Finset.sum_comm, ← smul_neg, ← Finset.sum_neg_distrib]
  have hc : (starRingEnd ℂ) (1 / 4 : ℂ) = 1 / 4 := by rw [map_div₀, map_one, map_ofNat]
  rw [hc]
  congr 1
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  have hqp : h q p = - h p q := by
    have := congrFun (congrFun hh p) q
    simpa [Matrix.transpose_apply] using this
  rw [hqp]
  push_cast
  rw [neg_smul]

theorem exp_unitary {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m ℂ) (hA : Aᴴ = -A) :
    (NormedSpace.exp A)ᴴ * NormedSpace.exp A = 1 := by
  rw [← Matrix.exp_conjTranspose, hA,
    ← Matrix.exp_add_of_commute _ _ (Commute.neg_left (Commute.refl A)), neg_add_cancel,
    NormedSpace.exp_zero]

theorem listProd_unitary (n : ℕ) :
    ∀ hs : List (Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ), (∀ h ∈ hs, h.transpose = -h) →
      ((hs.map (fun h => NormedSpace.exp (quadGen n h))).prod)ᴴ *
        (hs.map (fun h => NormedSpace.exp (quadGen n h))).prod = 1
  | [], _ => by simp
  | h :: hs, hh => by
    rw [List.map_cons, List.prod_cons, Matrix.conjTranspose_mul]
    have ih := listProd_unitary n hs (fun h' h'm => hh h' (List.mem_cons_of_mem _ h'm))
    have h1 := exp_unitary (quadGen n h) (quadGen_skew n h (hh h List.mem_cons_self))
    calc ((hs.map (fun h => NormedSpace.exp (quadGen n h))).prod)ᴴ *
          (NormedSpace.exp (quadGen n h))ᴴ * (NormedSpace.exp (quadGen n h) *
            (hs.map (fun h => NormedSpace.exp (quadGen n h))).prod)
        = ((hs.map (fun h => NormedSpace.exp (quadGen n h))).prod)ᴴ *
          ((NormedSpace.exp (quadGen n h))ᴴ * NormedSpace.exp (quadGen n h)) *
            (hs.map (fun h => NormedSpace.exp (quadGen n h))).prod := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h1, Matrix.mul_one, ih]

theorem Gf_norm (n : ℕ) (g : Ell2 (Qubits n)) (hg : g ∈ Gf n) : ‖g‖ = 1 := by
  obtain ⟨θ, hs, hhs, b, hgx⟩ := hg
  set U := (hs.map (fun h => NormedSpace.exp (quadGen n h))).prod with hU
  set e : Qubits n → ℂ := Pi.single (refState n b) 1 with he
  have hUU : Uᴴ * U = 1 := listProd_unitary n hs hhs
  have hphase : (starRingEnd ℂ) (Complex.exp (θ * Complex.I)) * Complex.exp (θ * Complex.I) = 1 := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    simp [Complex.conj_ofReal]
  have hin : inner ℂ g g = 1 := by
    rw [lp.inner_eq_tsum, tsum_fintype]
    have : ∀ x, inner ℂ (g x) (g x) = star ((U.mulVec e) x) * (U.mulVec e) x := by
      intro x
      rw [hgx x, RCLike.inner_apply', map_mul]
      have : (starRingEnd ℂ) ((U.mulVec e) x) = star ((U.mulVec e) x) := rfl
      rw [this]
      calc (starRingEnd ℂ) (Complex.exp (θ * Complex.I)) * star ((U.mulVec e) x) *
            (Complex.exp (θ * Complex.I) * (U.mulVec e) x)
          = ((starRingEnd ℂ) (Complex.exp (θ * Complex.I)) * Complex.exp (θ * Complex.I)) *
            (star ((U.mulVec e) x) * (U.mulVec e) x) := by ring
        _ = star ((U.mulVec e) x) * (U.mulVec e) x := by rw [hphase, one_mul]
    rw [Finset.sum_congr rfl (fun x _ => this x)]
    change (star (U.mulVec e)) ⬝ᵥ (U.mulVec e) = 1
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hUU, Matrix.vecMul_one]
    simp [he, dotProduct, Pi.single_apply]
  have h2 : ‖g‖ ^ 2 = 1 := by
    rw [@norm_sq_eq_re_inner ℂ, hin]
    simp
  nlinarith [norm_nonneg g]

end W3II1

open GaussFlowTest
open GaussTesting FermiCap.Gaussian Asymptotics

/-- **Theorem II.1** (non-tolerant testing of Gaussian states), arXiv:2609.40270v1, p. 3.
For pure fermionic Gaussian states (both parities, `n`-mode Fock space `ℂ^{2ⁿ}`) and for pure bosonic
Gaussian states (`ℓ²(ℕⁿ)`, arbitrary squeezing and displacement, no energy assumption) there is a
test that accepts every `ψ ∈ G` with certainty and rejects every unit `ψ` with `d_G(ψ) ≥ ε` with
probability at least `1 − δ`, using `O(ε⁻² log(1/δ))` copies independently of the number of modes;
it repeats one measurement on independent blocks of two copies (fermions) or three copies (bosons).

**Formalization Note.** `O(·)` is one constant `C` per family chosen before `n`, `ε`, `δ`; the range is
`0 < ε ≤ 1`, `0 < δ ≤ 1/2` (declared reading). A block tester (published `GaussTesting.BlockTester`)
applies one effect on `H^{⊗2}` (resp. `H^{⊗3}`) to `M` independent blocks and decides from the
outcome string; it uses `2M` (resp. `3M`) copies. -/
theorem solution :
    (∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (ε δ : ℝ), 0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 / 2 →
      ∃ T : BlockTester (Qubits n) 2,
        (∀ g ∈ Gf n, T.acceptProb g = 1) ∧
        (∀ ψ : Ell2 (Qubits n), ‖ψ‖ = 1 → ε ≤ distTo ψ (Gf n) → T.acceptProb ψ ≤ δ) ∧
        ((2 * T.rounds : ℕ) : ℝ) ≤ C * (ε ^ 2)⁻¹ * Real.log (1 / δ)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (ε δ : ℝ), 0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 / 2 →
      ∃ T : BlockTester (Fin n → ℕ) 3,
        (∀ g ∈ Gb n, T.acceptProb g = 1) ∧
        (∀ ψ : Ell2 (Fin n → ℕ), ‖ψ‖ = 1 → ε ≤ distTo ψ (Gb n) → T.acceptProb ψ ≤ δ) ∧
        ((3 * T.rounds : ℕ) : ℝ) ≤ C * (ε ^ 2)⁻¹ * Real.log (1 / δ)) := by
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  refine ⟨⟨20, by norm_num, ?_⟩, ⟨78, by norm_num, ?_⟩⟩
  · intro n ε δ hε hε1 hδ hδ2
    have hε2 : 0 < ε ^ 2 := by positivity
    have hε21 : ε ^ 2 ≤ 1 := by nlinarith
    have hlog : Real.log 2 ≤ Real.log (1 / δ) :=
      Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hδ]; linarith)
    have hinv1 : 1 ≤ (ε ^ 2)⁻¹ := (one_le_inv₀ hε2).2 hε21
    have hX : 1 ≤ 2 * ((ε ^ 2)⁻¹ * Real.log (1 / δ)) := by nlinarith
    set L : ℝ := ellK (1 / 8) (ε ^ 2) with hLdef
    have hLlow : ε ^ 2 / 8 ≤ L := by
      rw [hLdef]
      unfold ellK
      split_ifs with h
      · nlinarith
      · linarith
    have hL0 : 0 < L := by linarith
    have hL1 : L ≤ 1 := by
      rw [hLdef]
      unfold ellK
      split_ifs
      · nlinarith
      · norm_num
    refine ⟨W3II1.mkTester (testGf n) ⌈L⁻¹ * Real.log (1 / δ)⌉₊, ?_, ?_, ?_⟩
    · intro g hg
      rw [W3II1.mkTester_acceptProb]
      have hg1 := W3II1.Gf_norm n g hg
      obtain ⟨⟨hl, hu⟩, -⟩ := theorem_E_6 n g hg1
      rw [W3II1.distTo_self _ g hg hg1] at hl hu
      have hu' : rejProb (testGf n) g ≤ 0 := by simpa [Uq] using hu
      have hl' : 0 ≤ rejProb (testGf n) g := by simpa [ellK] using hl
      have h0 : rejProb (testGf n) g = 0 := le_antisymm hu' hl'
      rw [h0]
      simp
    · intro ψ hψ hfar
      rw [W3II1.mkTester_acceptProb]
      obtain ⟨⟨hl, hu⟩, -⟩ := theorem_E_6 n ψ hψ
      have hd0 := W3II1.distTo_nonneg ψ (Gf n)
      have hd1 := W3II1.distTo_le_one ψ (Gf n)
      have hd2 : distTo ψ (Gf n) ^ 2 ≤ 1 := by nlinarith
      have hr1 : rejProb (testGf n) ψ ≤ 1 := hu.trans (W3II1.Uq_le_one 2 hd2)
      have hrL : L ≤ rejProb (testGf n) ψ :=
        (W3II1.ellK_mono (by norm_num) (pow_le_pow_left₀ hε.le hfar 2)).trans hl
      exact (proposition_C_1.1 L δ hL0 hL1 hδ (by linarith)).2 _ hrL hr1
    · rw [W3II1.mkTester_rounds]
      have hlog0 : 0 ≤ Real.log (1 / δ) := by
        have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
        linarith
      have hA : 0 ≤ L⁻¹ * Real.log (1 / δ) := mul_nonneg (inv_nonneg.2 hL0.le) hlog0
      have hceil := Nat.ceil_lt_add_one hA
      have hLinv : L⁻¹ ≤ 8 * (ε ^ 2)⁻¹ := by
        have h1 := inv_anti₀ (by positivity : 0 < ε ^ 2 / 8) hLlow
        have h2 : (ε ^ 2 / 8)⁻¹ = 8 * (ε ^ 2)⁻¹ := by field_simp
        linarith
      have hA8 : L⁻¹ * Real.log (1 / δ) ≤ 8 * ((ε ^ 2)⁻¹ * Real.log (1 / δ)) := by
        have := mul_le_mul_of_nonneg_right hLinv hlog0
        linarith
      push_cast
      have he : 20 * (ε ^ 2)⁻¹ * Real.log (1 / δ) = 20 * ((ε ^ 2)⁻¹ * Real.log (1 / δ)) := by ring
      rw [he]
      linarith
  · intro n ε δ hε hε1 hδ hδ2
    have hε2 : 0 < ε ^ 2 := by positivity
    have hε21 : ε ^ 2 ≤ 1 := by nlinarith
    have hlog : Real.log 2 ≤ Real.log (1 / δ) :=
      Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hδ]; linarith)
    have hinv1 : 1 ≤ (ε ^ 2)⁻¹ := (one_le_inv₀ hε2).2 hε21
    have hX : 1 ≤ 2 * ((ε ^ 2)⁻¹ * Real.log (1 / δ)) := by nlinarith
    set L : ℝ := ε ^ 2 / 24 with hLdef
    have hL0 : 0 < L := by positivity
    have hL1 : L ≤ 1 := by rw [hLdef]; linarith
    refine ⟨W3II1.mkTester (testGq n 3) ⌈L⁻¹ * Real.log (1 / δ)⌉₊, ?_, ?_, ?_⟩
    · intro g hg
      rw [W3II1.mkTester_acceptProb]
      have hg1 : ‖g‖ = 1 := hg.1
      obtain ⟨-, ⟨-, -, hu⟩, ⟨-, hl⟩, -⟩ := theorem_F_12 n g hg1
      rw [W3II1.distTo_self _ g hg hg1] at hl hu
      have hu' : rejProb (testGq n 3) g ≤ 0 := by simpa [Uq] using hu
      have hl' : 0 ≤ rejProb (testGq n 3) g := by simpa using hl
      have h0 : rejProb (testGq n 3) g = 0 := le_antisymm hu' hl'
      rw [h0]
      simp
    · intro ψ hψ hfar
      rw [W3II1.mkTester_acceptProb]
      obtain ⟨-, ⟨-, -, hu⟩, ⟨-, hl⟩, -⟩ := theorem_F_12 n ψ hψ
      have hd0 := W3II1.distTo_nonneg ψ (Gb n)
      have hd1 := W3II1.distTo_le_one ψ (Gb n)
      have hd2 : distTo ψ (Gb n) ^ 2 ≤ 1 := by nlinarith
      have hr1 : rejProb (testGq n 3) ψ ≤ 1 := hu.trans (W3II1.Uq_le_one 3 hd2)
      have hrL : L ≤ rejProb (testGq n 3) ψ := by
        have := pow_le_pow_left₀ hε.le hfar 2
        rw [hLdef]
        linarith
      exact (proposition_C_1.1 L δ hL0 hL1 hδ (by linarith)).2 _ hrL hr1
    · rw [W3II1.mkTester_rounds]
      have hlog0 : 0 ≤ Real.log (1 / δ) := by
        have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
        linarith
      have hA : 0 ≤ L⁻¹ * Real.log (1 / δ) := mul_nonneg (inv_nonneg.2 hL0.le) hlog0
      have hceil := Nat.ceil_lt_add_one hA
      have hLinv : L⁻¹ = 24 * (ε ^ 2)⁻¹ := by rw [hLdef]; field_simp
      have hA8 : L⁻¹ * Real.log (1 / δ) = 24 * ((ε ^ 2)⁻¹ * Real.log (1 / δ)) := by
        rw [hLinv]; ring
      push_cast
      have he : 78 * (ε ^ 2)⁻¹ * Real.log (1 / δ) = 78 * ((ε ^ 2)⁻¹ * Real.log (1 / δ)) := by ring
      rw [he]
      linarith
