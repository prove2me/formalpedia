-- Prove2me | solution 1 for FractionalTorusHeatTrace.epsteinZeta_summable_and_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shiv__0
-- created : 2026-12-03T11:03:35.903465+00:00
-- url     : https://prove2.me/submissions/d48d456b-d6c0-4557-84f1-e4fda4657ad7

import Definitions.hex_e6.hex_c2.Def_FractionalTorusHeatTrace_Resurgence
import Theorems.hex_f5.hex_1c.Thm_FractionalTorusHeatTrace_shortestNonzeroLength_pos_and_le
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.PSeries

set_option autoImplicit false

namespace FractionalTorusHeatTrace

/-- Elementary difference-of-powers upper bound: for `0 ≤ b ≤ a` and `1 ≤ d`,
`a^d - b^d ≤ (a - b) * d * a^(d - 1)`. -/
private lemma pow_sub_pow_le_mul {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) :
    ∀ d : ℕ, 1 ≤ d → a ^ d - b ^ d ≤ (a - b) * (d : ℝ) * a ^ (d - 1) := by
  intro d hd
  induction d, hd using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    have ha : 0 ≤ a := le_trans hb hab
    have hpow_le : b ^ k ≤ a ^ k := pow_le_pow_left₀ hb hab k
    have hstep : a * a ^ (k - 1) = a ^ k := by
      rw [← pow_succ']
      congr 1
      omega
    have h1 : b * (a ^ k - b ^ k) ≤ a * (a ^ k - b ^ k) :=
      mul_le_mul_of_nonneg_right hab (sub_nonneg.mpr hpow_le)
    have h2 : a * (a ^ k - b ^ k) ≤ a * ((a - b) * (k : ℝ) * a ^ (k - 1)) :=
      mul_le_mul_of_nonneg_left ih ha
    have h3 : a * ((a - b) * (k : ℝ) * a ^ (k - 1)) = (a - b) * (k : ℝ) * a ^ k := by
      calc
        a * ((a - b) * (k : ℝ) * a ^ (k - 1))
            = (a - b) * (k : ℝ) * (a * a ^ (k - 1)) := by ring
        _ = (a - b) * (k : ℝ) * a ^ k := by rw [hstep]
    have hdecomp : a ^ (k + 1) - b ^ (k + 1) = (a - b) * a ^ k + b * (a ^ k - b ^ k) := by
      rw [pow_succ', pow_succ']
      ring
    rw [hdecomp, Nat.add_sub_cancel]
    push_cast
    linarith

/-- The integer cube `[-r, r]^ι` as a `Finset`. -/
private noncomputable def intBox (ι : Type*) [Fintype ι] [DecidableEq ι] (r : ℕ) : Finset (ι → ℤ) :=
  Fintype.piFinset (fun _ : ι => Finset.Icc (-(r : ℤ)) (r : ℤ))

private lemma mem_intBox_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ} {m : ι → ℤ} :
    m ∈ intBox ι r ↔ ∀ i : ι, (m i).natAbs ≤ r := by
  simp only [intBox, Fintype.mem_piFinset, Finset.mem_Icc]
  refine forall_congr' fun i => ?_
  omega

private lemma card_intBox (ι : Type*) [Fintype ι] [DecidableEq ι] (r : ℕ) :
    (intBox ι r).card = (2 * r + 1) ^ Fintype.card ι := by
  rw [intBox, Fintype.card_piFinset]
  have hIcc : (Finset.Icc (-(r : ℤ)) (r : ℤ)).card = 2 * r + 1 := by
    rw [Int.card_Icc]
    omega
  simp [hIcc]

/-- Summability of `max_i |m_i|^(-s)` over `m ∈ (ι → ℤ) \ {0}` for `s > card ι ≥ 1`. -/
private lemma summable_sup_natAbs_rpow_neg
    {ι : Type*} [Fintype ι] (hcard_pos : 1 ≤ Fintype.card ι)
    (s : ℝ) (hs : (Fintype.card ι : ℝ) < s) :
    Summable (fun m : { m : ι → ℤ // m ≠ 0 } =>
      ((Finset.univ.sup (fun i : ι => (m.1 i).natAbs) : ℕ) : ℝ) ^ (-s)) := by
  letI : DecidableEq ι := Classical.decEq ι
  set d : ℕ := Fintype.card ι
  let K : (ι → ℤ) → ℕ := fun m => Finset.univ.sup (fun i : ι => (m i).natAbs)
  have hK_pos : ∀ m : { m : ι → ℤ // m ≠ 0 }, 1 ≤ K m.1 := by
    intro m
    have hex : ∃ i : ι, m.1 i ≠ 0 := by
      by_contra hall
      push_neg at hall
      exact m.2 (funext hall)
    obtain ⟨i, hi⟩ := hex
    have h1 : 1 ≤ (m.1 i).natAbs := Nat.succ_le_iff.mpr (Int.natAbs_pos.mpr hi)
    exact le_trans h1 (Finset.le_sup (f := fun j : ι => (m.1 j).natAbs) (Finset.mem_univ i))
  have hK_mem_shell : ∀ m : { m : ι → ℤ // m ≠ 0 },
      m.1 ∈ intBox ι (K m.1) \ intBox ι (K m.1 - 1) := by
    intro m
    rw [Finset.mem_sdiff, mem_intBox_iff, mem_intBox_iff]
    refine ⟨fun i => Finset.le_sup (f := fun j : ι => (m.1 j).natAbs) (Finset.mem_univ i), ?_⟩
    intro hle
    have hsup : K m.1 ≤ K m.1 - 1 := Finset.sup_le fun i _ => hle i
    have h1 := hK_pos m
    omega
  -- Shell cardinality bound for `r ≥ 1`
  have hshell_card : ∀ r : ℕ, 1 ≤ r →
      ((intBox ι r \ intBox ι (r - 1)).card : ℝ) ≤
        2 * (d : ℝ) * (3 : ℝ) ^ (d - 1) * (r : ℝ) ^ (d - 1) := by
    intro r hr
    have hsub : intBox ι (r - 1) ⊆ intBox ι r := by
      intro m hm
      rw [mem_intBox_iff] at hm ⊢
      intro i
      have := hm i
      omega
    have hdisj : Disjoint (intBox ι r \ intBox ι (r - 1)) (intBox ι (r - 1)) :=
      disjoint_sdiff_self_left
    have hunion : (intBox ι r \ intBox ι (r - 1)) ∪ intBox ι (r - 1) = intBox ι r :=
      Finset.sdiff_union_of_subset hsub
    have hcard_add : (intBox ι r \ intBox ι (r - 1)).card + (intBox ι (r - 1)).card =
        (intBox ι r).card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hcard_eq : ((intBox ι r \ intBox ι (r - 1)).card : ℝ) =
        (2 * (r : ℝ) + 1) ^ d - (2 * (r : ℝ) - 1) ^ d := by
      have hcast : ((intBox ι r \ intBox ι (r - 1)).card : ℝ) + ((intBox ι (r - 1)).card : ℝ) =
          ((intBox ι r).card : ℝ) := by exact_mod_cast hcard_add
      have hc1 : ((intBox ι r).card : ℝ) = (2 * (r : ℝ) + 1) ^ d := by
        rw [card_intBox]; push_cast; rfl
      have hc2 : ((intBox ι (r - 1)).card : ℝ) = (2 * (r : ℝ) - 1) ^ d := by
        rw [card_intBox]
        have hnat : 2 * (r - 1) + 1 + 1 = 2 * r := by omega
        have h2r : ((2 * (r - 1) + 1 : ℕ) : ℝ) = 2 * (r : ℝ) - 1 := by
          have hc : ((2 * (r - 1) + 1 : ℕ) : ℝ) + 1 = 2 * (r : ℝ) := by exact_mod_cast hnat
          linarith
        rw [Nat.cast_pow, h2r]
      linarith
    rw [hcard_eq]
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hb0 : 0 ≤ 2 * (r : ℝ) - 1 := by linarith
    have hba : 2 * (r : ℝ) - 1 ≤ 2 * (r : ℝ) + 1 := by linarith
    have hpow1 := pow_sub_pow_le_mul hb0 hba d hcard_pos
    have h3r : (2 * (r : ℝ) + 1) ^ (d - 1) ≤ (3 * (r : ℝ)) ^ (d - 1) :=
      pow_le_pow_left₀ (by linarith) (by linarith) (d - 1)
    have hdiff : (2 * (r : ℝ) + 1) - (2 * (r : ℝ) - 1) = 2 := by ring
    rw [hdiff] at hpow1
    calc
      (2 * (r : ℝ) + 1) ^ d - (2 * (r : ℝ) - 1) ^ d
          ≤ 2 * (d : ℝ) * (2 * (r : ℝ) + 1) ^ (d - 1) := hpow1
      _ ≤ 2 * (d : ℝ) * (3 * (r : ℝ)) ^ (d - 1) :=
            mul_le_mul_of_nonneg_left h3r (by positivity)
      _ = 2 * (d : ℝ) * (3 : ℝ) ^ (d - 1) * (r : ℝ) ^ (d - 1) := by
            rw [mul_pow]; ring
  -- Comparison against the convergent p-series `∑ r^(-p)` with `p = s - (d - 1) > 1`
  have hd_sub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    have hnat : (d - 1) + 1 = d := by omega
    have hcast : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by exact_mod_cast hnat
    linarith
  let p : ℝ := s - ((d - 1 : ℕ) : ℝ)
  have hp : 1 < p := by dsimp [p]; linarith
  have hp_sum : Summable (fun r : ℕ => ((r : ℝ) ^ p)⁻¹) :=
    Real.summable_nat_rpow_inv.mpr hp
  let M : ℝ := 2 * (d : ℝ) * (3 : ℝ) ^ (d - 1)
  have hM0 : 0 ≤ M := by positivity
  refine summable_of_sum_le (c := M * ∑' r : ℕ, ((r : ℝ) ^ p)⁻¹)
    (fun m => Real.rpow_nonneg (Nat.cast_nonneg _) _) (fun F => ?_)
  let R : ℕ := F.sup (fun m => K m.1)
  have hmaps : ∀ m ∈ F, K m.1 ∈ Finset.Icc 1 R := by
    intro m hm
    exact Finset.mem_Icc.mpr ⟨hK_pos m, Finset.le_sup (f := fun x => K x.1) hm⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber_le : ∀ r ∈ Finset.Icc 1 R,
      ∑ m ∈ F.filter (fun m => K m.1 = r), ((K m.1 : ℕ) : ℝ) ^ (-s) ≤
        M * ((r : ℝ) ^ p)⁻¹ := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hr0 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hr1)
    have hcongr : ∑ m ∈ F.filter (fun m => K m.1 = r), ((K m.1 : ℕ) : ℝ) ^ (-s) =
        ((F.filter (fun m => K m.1 = r)).card : ℝ) * (r : ℝ) ^ (-s) := by
      calc
        ∑ m ∈ F.filter (fun m => K m.1 = r), ((K m.1 : ℕ) : ℝ) ^ (-s)
            = ∑ _m ∈ F.filter (fun m => K m.1 = r), (r : ℝ) ^ (-s) := by
              refine Finset.sum_congr rfl fun m hm => ?_
              rw [(Finset.mem_filter.mp hm).2]
        _ = ((F.filter (fun m => K m.1 = r)).card : ℝ) * (r : ℝ) ^ (-s) := by
              simp
    rw [hcongr]
    have hcard_le : (F.filter (fun m => K m.1 = r)).card ≤ (intBox ι r \ intBox ι (r - 1)).card := by
      refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
      · intro m hm
        simp only [Finset.mem_coe, Finset.mem_filter] at hm
        simp only [Finset.mem_coe]
        rw [← hm.2]
        exact hK_mem_shell m
      · intro m₁ _ m₂ _ h
        exact Subtype.ext h
    have hcard_real : ((F.filter (fun m => K m.1 = r)).card : ℝ) ≤
        M * (r : ℝ) ^ (d - 1) :=
      le_trans (by exact_mod_cast hcard_le) (hshell_card r hr1)
    have hmul := mul_le_mul_of_nonneg_right hcard_real (Real.rpow_nonneg hr0.le (-s))
    have hexp : (r : ℝ) ^ (d - 1) * (r : ℝ) ^ (-s) = ((r : ℝ) ^ p)⁻¹ := by
      rw [← Real.rpow_natCast (r : ℝ) (d - 1), ← Real.rpow_add hr0, ← Real.rpow_neg hr0.le]
      congr 1
      dsimp [p]
      ring
    calc
      ((F.filter (fun m => K m.1 = r)).card : ℝ) * (r : ℝ) ^ (-s)
          ≤ (M * (r : ℝ) ^ (d - 1)) * (r : ℝ) ^ (-s) := hmul
      _ = M * ((r : ℝ) ^ (d - 1) * (r : ℝ) ^ (-s)) := by ring
      _ = M * ((r : ℝ) ^ p)⁻¹ := by rw [hexp]
  calc
    ∑ r ∈ Finset.Icc 1 R, ∑ m ∈ F.filter (fun m => K m.1 = r), ((K m.1 : ℕ) : ℝ) ^ (-s)
        ≤ ∑ r ∈ Finset.Icc 1 R, M * ((r : ℝ) ^ p)⁻¹ := Finset.sum_le_sum hfiber_le
    _ = M * ∑ r ∈ Finset.Icc 1 R, ((r : ℝ) ^ p)⁻¹ := (Finset.mul_sum _ _ _).symm
    _ ≤ M * ∑' r : ℕ, ((r : ℝ) ^ p)⁻¹ :=
          mul_le_mul_of_nonneg_left
            (hp_sum.sum_le_tsum (Finset.Icc 1 R) fun r _ => by positivity) hM0

theorem epsteinZeta_summable_and_bound_proof
    (d : ℕ) (hd : 1 ≤ d)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology L] [IsZLattice ℝ L]
    (s : ℝ) (hs : (d : ℝ) < s) :
    Summable (fun n : { n : L // (n : EuclideanSpace ℝ (Fin d)) ≠ 0 } =>
      ‖(n : EuclideanSpace ℝ (Fin d))‖ ^ (-s)) ∧
    0 < epsteinZeta L s ∧
    (∀ s' : ℝ, s ≤ s' →
      epsteinZeta L s' ≤
        shortestNonzeroLength L ^ (s - s') * epsteinZeta L s) := by
  haveI : Module.Free ℤ L := ZLattice.module_free ℝ L
  haveI : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  let bL := Module.Free.chooseBasis ℤ L
  let ι := Module.Free.ChooseBasisIndex ℤ L
  let b : Module.Basis ι ℝ (EuclideanSpace ℝ (Fin d)) := bL.ofZLatticeBasis ℝ
  have hcard : Fintype.card ι = d := by
    have h1 := Module.finrank_eq_card_basis b
    rw [finrank_euclideanSpace_fin] at h1
    exact h1.symm
  have hcard_pos : 1 ≤ Fintype.card ι := by omega
  have hι_ne : (Finset.univ : Finset ι).Nonempty := by
    haveI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    exact Finset.univ_nonempty
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hd)
  have hs_pos : 0 < s := lt_trans hd_pos hs
  -- Continuous linear coordinate projection onto the lattice basis `b`
  let T : EuclideanSpace ℝ (Fin d) →L[ℝ] (ι → ℝ) :=
    b.equivFun.toLinearMap.toContinuousLinearMap
  let C : ℝ := max ‖T‖ 1
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hT_coord : ∀ (v : L) (i : ι),
      T (v : EuclideanSpace ℝ (Fin d)) i = ((bL.repr v i : ℤ) : ℝ) := by
    intro v i
    have hv : (v : EuclideanSpace ℝ (Fin d)) =
        ∑ j : ι, ((bL.repr v j : ℤ) : ℝ) • b j := by
      have hvL : v = ∑ j : ι, (bL.repr v j) • bL j := (bL.sum_repr v).symm
      calc
        (v : EuclideanSpace ℝ (Fin d))
            = ((∑ j : ι, (bL.repr v j) • bL j : L) : EuclideanSpace ℝ (Fin d)) :=
              congrArg Subtype.val hvL
        _ = ∑ j : ι, ((bL.repr v j) • bL j : L).1 := by
              rw [AddSubmonoidClass.coe_finsetSum]
        _ = ∑ j : ι, ((bL.repr v j : ℤ) : ℝ) • b j := by
              have hzsmul : ∀ (k : ℤ) (x : EuclideanSpace ℝ (Fin d)),
                  k • x = (k : ℝ) • x := by
                intro k x
                induction k using Int.induction_on with
                | zero => simp
                | succ n ih => rw [add_zsmul, one_zsmul, ih]; push_cast; rw [add_smul, one_smul]
                | pred n ih => rw [sub_zsmul, one_zsmul, ih]; push_cast; rw [sub_smul, one_smul]; abel
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [SetLike.val_smul, hzsmul]
              dsimp [b]
              rw [Module.Basis.ofZLatticeBasis_apply]
    change b.equivFun (v : EuclideanSpace ℝ (Fin d)) i = ((bL.repr v i : ℤ) : ℝ)
    rw [hv, map_sum]
    simp [map_smul, Finsupp.single_apply]
  -- 1. Summability of `‖n‖^(-s)` over `n ∈ L \ {0}`
  let coordMap : { n : L // (n : EuclideanSpace ℝ (Fin d)) ≠ 0 } → { m : ι → ℤ // m ≠ 0 } :=
    fun n => ⟨fun i => bL.repr n.1 i, by
      intro h0
      apply n.2
      have hL0 : n.1 = 0 := by
        apply bL.repr.injective
        ext i
        simpa using congrFun h0 i
      simp [hL0]⟩
  have hcoord_inj : Function.Injective coordMap := by
    intro n₁ n₂ h
    apply Subtype.ext
    apply bL.repr.injective
    ext i
    exact congrFun (congrArg Subtype.val h) i
  have hbase_sum := summable_sup_natAbs_rpow_neg hcard_pos s (by rwa [hcard])
  have hdom_sum : Summable (fun n : { n : L // (n : EuclideanSpace ℝ (Fin d)) ≠ 0 } =>
      C ^ s * ((Finset.univ.sup (fun i : ι => (bL.repr n.1 i).natAbs) : ℕ) : ℝ) ^ (-s)) :=
    (hbase_sum.comp_injective hcoord_inj).mul_left (C ^ s)
  have hsum : Summable (fun n : { n : L // (n : EuclideanSpace ℝ (Fin d)) ≠ 0 } =>
      ‖(n : EuclideanSpace ℝ (Fin d))‖ ^ (-s)) := by
    refine Summable.of_nonneg_of_le (fun _ => Real.rpow_nonneg (norm_nonneg _) _) (fun n => ?_) hdom_sum
    let K : ℕ := Finset.univ.sup (fun i : ι => (bL.repr n.1 i).natAbs)
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ
      (fun i : ι => (bL.repr n.1 i).natAbs) hι_ne
    have hK_le_i₀ : K ≤ (bL.repr n.1 i₀).natAbs :=
      Finset.sup_le fun i _ => hi₀ i (Finset.mem_univ i)
    have hK_pos : 0 < (K : ℝ) := by
      have hex : ∃ i : ι, bL.repr n.1 i ≠ 0 := by
        by_contra hall
        push_neg at hall
        exact (coordMap n).2 (funext hall)
      obtain ⟨i, hi⟩ := hex
      have h1 : 1 ≤ K := le_trans (Nat.succ_le_iff.mpr (Int.natAbs_pos.mpr hi))
        (Finset.le_sup (f := fun j : ι => (bL.repr n.1 j).natAbs) (Finset.mem_univ i))
      exact_mod_cast (Nat.succ_le_iff.mp h1)
    have hK_bound : (K : ℝ) ≤ C * ‖(n : EuclideanSpace ℝ (Fin d))‖ := by
      calc
        (K : ℝ) ≤ ((bL.repr n.1 i₀).natAbs : ℝ) := by exact_mod_cast hK_le_i₀
        _ = |((bL.repr n.1 i₀ : ℤ) : ℝ)| := by simp [Int.cast_abs]
        _ = ‖T (n : EuclideanSpace ℝ (Fin d)) i₀‖ := by
              rw [← hT_coord n.1 i₀, Real.norm_eq_abs]
        _ ≤ ‖T (n : EuclideanSpace ℝ (Fin d))‖ := norm_le_pi_norm _ i₀
        _ ≤ ‖T‖ * ‖(n : EuclideanSpace ℝ (Fin d))‖ := T.le_opNorm _
        _ ≤ C * ‖(n : EuclideanSpace ℝ (Fin d))‖ :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    have hdiv_le : (K : ℝ) / C ≤ ‖(n : EuclideanSpace ℝ (Fin d))‖ :=
      (div_le_iff₀ hCpos).mpr (by linarith)
    have hrpow : ‖(n : EuclideanSpace ℝ (Fin d))‖ ^ (-s) ≤ ((K : ℝ) / C) ^ (-s) :=
      Real.rpow_le_rpow_of_nonpos (div_pos hK_pos hCpos) hdiv_le (by linarith)
    have hrhs : ((K : ℝ) / C) ^ (-s) = C ^ s * (K : ℝ) ^ (-s) := by
      rw [Real.div_rpow hK_pos.le hCpos.le, Real.rpow_neg hCpos.le, div_inv_eq_mul, mul_comm]
    simpa [hrhs] using hrpow
  -- 2. Strict positivity `0 < epsteinZeta L s` via a nonzero basis vector
  have hpos : 0 < epsteinZeta L s := by
    obtain ⟨i₀, _⟩ := hι_ne
    have hne0 : ((bL i₀ : L) : EuclideanSpace ℝ (Fin d)) ≠ 0 := by
      rw [← show b i₀ = ((bL i₀ : L) : EuclideanSpace ℝ (Fin d)) by
        dsimp [b]; rw [Module.Basis.ofZLatticeBasis_apply]]
      exact b.ne_zero i₀
    let n₀ : { n : L // (n : EuclideanSpace ℝ (Fin d)) ≠ 0 } := ⟨bL i₀, hne0⟩
    have hterm_pos : 0 < ‖(n₀ : EuclideanSpace ℝ (Fin d))‖ ^ (-s) :=
      Real.rpow_pos_of_pos (norm_pos_iff.mpr n₀.2) _
    have hle_sum : ‖(n₀ : EuclideanSpace ℝ (Fin d))‖ ^ (-s) ≤ epsteinZeta L s :=
      hsum.le_tsum n₀ fun n _ => Real.rpow_nonneg (norm_nonneg _) _
    exact lt_of_lt_of_le hterm_pos hle_sum
  -- 3. Uniform tail bound for all `s' ≥ s`
  have htail : ∀ s' : ℝ, s ≤ s' →
      epsteinZeta L s' ≤ shortestNonzeroLength L ^ (s - s') * epsteinZeta L s := by
    intro s' hs'
    obtain ⟨hlpos, hle⟩ := shortestNonzeroLength_pos_and_le d hd L
    set l : ℝ := shortestNonzeroLength L
    have hpt : ∀ n : { n : L // (n : EuclideanSpace ℝ (Fin d)) ≠ 0 },
        ‖(n : EuclideanSpace ℝ (Fin d))‖ ^ (-s') ≤
          l ^ (s - s') * ‖(n : EuclideanSpace ℝ (Fin d))‖ ^ (-s) := by
      intro n
      have hn_pos : 0 < ‖(n : EuclideanSpace ℝ (Fin d))‖ := norm_pos_iff.mpr n.2
      have hln : l ≤ ‖(n : EuclideanSpace ℝ (Fin d))‖ :=
        hle (n.1 : EuclideanSpace ℝ (Fin d)) n.1.2 n.2
      have hdiff_le : ‖(n : EuclideanSpace ℝ (Fin d))‖ ^ (s - s') ≤ l ^ (s - s') :=
        Real.rpow_le_rpow_of_nonpos hlpos hln (by linarith)
      have hmul := mul_le_mul_of_nonneg_right hdiff_le (Real.rpow_nonneg hn_pos.le (-s))
      rw [← Real.rpow_add hn_pos, show (s - s') + (-s) = -s' by ring] at hmul
      exact hmul
    have hsum' : Summable (fun n : { n : L // (n : EuclideanSpace ℝ (Fin d)) ≠ 0 } =>
        ‖(n : EuclideanSpace ℝ (Fin d))‖ ^ (-s')) :=
      Summable.of_nonneg_of_le (fun _ => Real.rpow_nonneg (norm_nonneg _) _) hpt
        (hsum.mul_left (l ^ (s - s')))
    rw [epsteinZeta, epsteinZeta, ← tsum_mul_left]
    exact hasSum_le hpt hsum'.hasSum (hsum.mul_left (l ^ (s - s'))).hasSum
  exact ⟨hsum, hpos, htail⟩

end FractionalTorusHeatTrace

theorem solution
    (d : ℕ) (hd : 1 ≤ d)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology L] [IsZLattice ℝ L]
    (s : ℝ) (hs : (d : ℝ) < s) :
    Summable (fun n : { n : L // (n : EuclideanSpace ℝ (Fin d)) ≠ 0 } =>
      ‖(n : EuclideanSpace ℝ (Fin d))‖ ^ (-s)) ∧
    0 < FractionalTorusHeatTrace.epsteinZeta L s ∧
    (∀ s' : ℝ, s ≤ s' →
      FractionalTorusHeatTrace.epsteinZeta L s' ≤
        FractionalTorusHeatTrace.shortestNonzeroLength L ^ (s - s') *
          FractionalTorusHeatTrace.epsteinZeta L s) := by
  exact FractionalTorusHeatTrace.epsteinZeta_summable_and_bound_proof d hd L s hs
