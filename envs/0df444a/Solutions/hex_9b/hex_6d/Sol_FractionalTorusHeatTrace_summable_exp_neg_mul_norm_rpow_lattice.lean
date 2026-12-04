-- Prove2me | solution 1 for FractionalTorusHeatTrace.summable_exp_neg_mul_norm_rpow_lattice
-- status  : ACCEPTED   (prove)
-- author  : @Shiv__0
-- created : 2026-12-02T16:07:41.207888+00:00
-- url     : https://prove2.me/submissions/1b639ae6-f087-4c2f-8eda-325fae6362ea

import Definitions.hex_af.hex_2d.Def_FractionalTorusHeatTrace_Lattice
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option autoImplicit false

namespace FractionalTorusHeatTrace

/-- 1D stretched-exponential summability on `ℕ`: `∑' n : ℕ, exp (-a * n^α) < ∞` for `a, α > 0`. -/
private lemma summable_exp_neg_mul_nat_rpow (α a : ℝ) (hα : 0 < α) (ha : 0 < a) :
    Summable (fun n : ℕ => Real.exp (-a * (n : ℝ) ^ α)) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / α)
  have hNα : 2 < (N : ℝ) * α := (div_lt_iff₀ hα).mp hN
  rw [← summable_nat_add_iff 1]
  have hdom : Summable (fun n : ℕ => ((N.factorial : ℝ) / a ^ N) * (((n + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹) := by
    have h2 : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹) :=
      (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num))
    exact h2.mul_left _
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_) hdom
  set m : ℝ := ((n + 1 : ℕ) : ℝ)
  have hm1 : 1 ≤ m := by dsimp [m]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one hm1
  set x : ℝ := a * m ^ α
  have hx0 : 0 < x := mul_pos ha (Real.rpow_pos_of_pos hm0 α)
  have hexp_ge : x ^ N / (N.factorial : ℝ) ≤ Real.exp x := by
    have hsum := Real.sum_le_exp_of_nonneg hx0.le (N + 1)
    have hmem : N ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_self N)
    have hterm := Finset.single_le_sum
      (f := fun i => x ^ i / (i.factorial : ℝ))
      (fun i _ => div_nonneg (pow_nonneg hx0.le i) (Nat.cast_nonneg _)) hmem
    exact hterm.trans hsum
  have hexp_le : Real.exp (-x) ≤ (N.factorial : ℝ) / x ^ N := by
    rw [Real.exp_neg]
    have hpos : 0 < x ^ N / (N.factorial : ℝ) :=
      div_pos (pow_pos hx0 N) (Nat.cast_pos.mpr (Nat.factorial_pos N))
    have hinv := inv_anti₀ hpos hexp_ge
    rwa [inv_div] at hinv
  have hxN : x ^ N = a ^ N * m ^ ((N : ℝ) * α) := by
    dsimp [x]
    rw [mul_pow, ← Real.rpow_natCast (m ^ α) N, ← Real.rpow_mul hm0.le, mul_comm α (N : ℝ)]
  have hm_pow : m ^ (2 : ℕ) ≤ m ^ ((N : ℝ) * α) := by
    rw [← Real.rpow_natCast m 2]
    exact Real.rpow_le_rpow_of_exponent_le hm1 (by exact_mod_cast hNα.le)
  have hden : a ^ N * m ^ (2 : ℕ) ≤ x ^ N := by
    rw [hxN]
    exact mul_le_mul_of_nonneg_left hm_pow (pow_nonneg ha.le N)
  have hden_pos : 0 < a ^ N * m ^ (2 : ℕ) := mul_pos (pow_pos ha N) (pow_pos hm0 2)
  have hbound : (N.factorial : ℝ) / x ^ N ≤ (N.factorial : ℝ) / (a ^ N * m ^ (2 : ℕ)) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) hden_pos hden
  calc
    Real.exp (-a * m ^ α)
        = Real.exp (-x) := by dsimp [x]; congr 1; ring
    _ ≤ (N.factorial : ℝ) / x ^ N := hexp_le
    _ ≤ (N.factorial : ℝ) / (a ^ N * m ^ (2 : ℕ)) := hbound
    _ = ((N.factorial : ℝ) / a ^ N) * (m ^ (2 : ℕ))⁻¹ := by ring

/-- 1D stretched-exponential summability on `ℤ`. -/
private lemma summable_exp_neg_mul_int_rpow (α a : ℝ) (hα : 0 < α) (ha : 0 < a) :
    Summable (fun z : ℤ => Real.exp (-a * |(z : ℝ)| ^ α)) := by
  rw [summable_int_iff_summable_nat_and_neg]
  have hnat : Summable (fun n : ℕ => Real.exp (-a * (n : ℝ) ^ α)) :=
    summable_exp_neg_mul_nat_rpow α a hα ha
  constructor
  · simpa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using hnat
  · simpa [abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using hnat

/-- Product summability on `ι → ℤ` for any finite index type `ι`. -/
private lemma summable_pi_fintype_prod {ι : Type*} [Fintype ι]
    (f : ℤ → ℝ) (hf0 : ∀ z, 0 ≤ f z) (hf : Summable f) :
    Summable (fun m : ι → ℤ => ∏ i : ι, f (m i)) := by
  classical
  have hnonneg : ∀ m : ι → ℤ, 0 ≤ ∏ i : ι, f (m i) :=
    fun m => Finset.prod_nonneg fun i _ => hf0 (m i)
  refine summable_of_sum_le (c := (∑' z : ℤ, f z) ^ Fintype.card ι) hnonneg fun u => ?_
  let S : Finset ℤ := u.biUnion fun m => Finset.univ.image m
  have hsub : u ⊆ Fintype.piFinset fun _ : ι => S := by
    intro m hm
    refine Fintype.mem_piFinset.mpr fun i => Finset.mem_biUnion.mpr ?_
    exact ⟨m, hm, Finset.mem_image_of_mem m (Finset.mem_univ i)⟩
  calc
    ∑ m ∈ u, ∏ i : ι, f (m i)
        ≤ ∑ m ∈ Fintype.piFinset (fun _ : ι => S), ∏ i : ι, f (m i) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => hnonneg m
    _ = ∏ _i : ι, ∑ z ∈ S, f z := Finset.sum_prod_piFinset S (fun _ z => f z)
    _ = (∑ z ∈ S, f z) ^ Fintype.card ι := by simp
    _ ≤ (∑' z : ℤ, f z) ^ Fintype.card ι :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun z _ => hf0 z)
            (hf.sum_le_tsum S fun z _ => hf0 z) _

theorem summable_exp_neg_mul_norm_rpow_lattice_proof
    (d : ℕ) (hd : 1 ≤ d)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology L] [IsZLattice ℝ L]
    (α c : ℝ) (hα : 0 < α) (hc : 0 < c) :
    Summable (fun v : L =>
      Real.exp (-c * ‖(v : EuclideanSpace ℝ (Fin d))‖ ^ α)) := by
  have : Module.Free ℤ L := ZLattice.module_free ℝ L
  have : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  let bL := Module.Free.chooseBasis ℤ L
  let ι := Module.Free.ChooseBasisIndex ℤ L
  let b : Module.Basis ι ℝ (EuclideanSpace ℝ (Fin d)) := bL.ofZLatticeBasis ℝ
  have hcard : Fintype.card ι = d := by
    have h1 := Module.finrank_eq_card_basis b
    rw [finrank_euclideanSpace_fin] at h1
    exact h1.symm
  have hd_pos : 0 < (Fintype.card ι : ℝ) := by
    rw [hcard]; exact_mod_cast (Nat.succ_le_iff.mp hd)
  let T : EuclideanSpace ℝ (Fin d) →L[ℝ] (ι → ℝ) :=
    b.equivFun.toLinearMap.toContinuousLinearMap
  let C : ℝ := max ‖T‖ 1
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hT_coord : ∀ (v : L) (i : ι), T (v : EuclideanSpace ℝ (Fin d)) i = ((bL.repr v i : ℤ) : ℝ) := by
    intro v i
    have hv : (v : EuclideanSpace ℝ (Fin d)) =
        ∑ j : ι, ((bL.repr v j : ℤ) : ℝ) • b j := by
      have hvL : v = ∑ j : ι, (bL.repr v j) • bL j := (bL.sum_repr v).symm
      calc
        (v : EuclideanSpace ℝ (Fin d))
            = ((∑ j : ι, (bL.repr v j) • bL j : L) : EuclideanSpace ℝ (Fin d)) :=
              congrArg Subtype.val hvL
        _ = ∑ j : ι, (bL.repr v j) • (bL j : EuclideanSpace ℝ (Fin d)) := by
              simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
        _ = ∑ j : ι, ((bL.repr v j : ℤ) : ℝ) • b j := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [← Int.cast_smul_eq_zsmul ℝ, Module.Basis.ofZLatticeBasis_apply]
    change b.equivFun (v : EuclideanSpace ℝ (Fin d)) i = ((bL.repr v i : ℤ) : ℝ)
    rw [hv, map_sum]
    simp [map_smul, Finsupp.single_apply]
  let a : ℝ := c / ((Fintype.card ι : ℝ) * C ^ α)
  have hapos : 0 < a := div_pos hc (mul_pos hd_pos (Real.rpow_pos_of_pos hCpos α))
  have hdom_pi : Summable (fun m : ι → ℤ => ∏ i : ι, Real.exp (-a * |(m i : ℝ)| ^ α)) :=
    summable_pi_fintype_prod
      (fun z : ℤ => Real.exp (-a * |(z : ℝ)| ^ α))
      (fun _ => (Real.exp_pos _).le)
      (summable_exp_neg_mul_int_rpow α a hα hapos)
  let eL : L ≃ (ι → ℤ) :=
    { toFun := fun v i => bL.repr v i
      invFun := fun m => bL.repr.symm (Finsupp.equivFunOnFinite.symm m)
      left_inv := fun v => by
        change bL.repr.symm (Finsupp.equivFunOnFinite.symm (Finsupp.equivFunOnFinite (bL.repr v))) = v
        simp
      right_inv := fun m => by ext i; simp }
  have hdom_L : Summable (fun v : L => ∏ i : ι, Real.exp (-a * |((bL.repr v i : ℤ) : ℝ)| ^ α)) :=
    eL.summable_iff.mpr hdom_pi
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun v => ?_) hdom_L
  have hcoord_le : ∀ i : ι, |((bL.repr v i : ℤ) : ℝ)| / C ≤ ‖(v : EuclideanSpace ℝ (Fin d))‖ := by
    intro i
    rw [div_le_iff₀ hCpos]
    calc
      |((bL.repr v i : ℤ) : ℝ)|
          = ‖T (v : EuclideanSpace ℝ (Fin d)) i‖ := by rw [← hT_coord v i, Real.norm_eq_abs]
      _ ≤ ‖T (v : EuclideanSpace ℝ (Fin d))‖ := norm_le_pi_norm _ i
      _ ≤ ‖T‖ * ‖(v : EuclideanSpace ℝ (Fin d))‖ := T.le_opNorm _
      _ ≤ C * ‖(v : EuclideanSpace ℝ (Fin d))‖ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      _ = ‖(v : EuclideanSpace ℝ (Fin d))‖ * C := mul_comm _ _
  have hsum_le : ∑ i : ι, a * |((bL.repr v i : ℤ) : ℝ)| ^ α ≤
      c * ‖(v : EuclideanSpace ℝ (Fin d))‖ ^ α := by
    have hterm : ∀ i : ι, a * |((bL.repr v i : ℤ) : ℝ)| ^ α ≤
        (c / (Fintype.card ι : ℝ)) * ‖(v : EuclideanSpace ℝ (Fin d))‖ ^ α := by
      intro i
      have hrpow : (|((bL.repr v i : ℤ) : ℝ)| / C) ^ α ≤
          ‖(v : EuclideanSpace ℝ (Fin d))‖ ^ α :=
        Real.rpow_le_rpow (div_nonneg (abs_nonneg _) hCpos.le) (hcoord_le i) hα.le
      rw [Real.div_rpow (abs_nonneg _) hCpos.le] at hrpow
      have hmul := mul_le_mul_of_nonneg_left hrpow (div_nonneg hc.le hd_pos.le)
      calc
        a * |((bL.repr v i : ℤ) : ℝ)| ^ α
            = (c / (Fintype.card ι : ℝ)) * (|((bL.repr v i : ℤ) : ℝ)| ^ α / C ^ α) := by
              dsimp [a]; ring
        _ ≤ (c / (Fintype.card ι : ℝ)) * ‖(v : EuclideanSpace ℝ (Fin d))‖ ^ α := hmul
    calc
      ∑ i : ι, a * |((bL.repr v i : ℤ) : ℝ)| ^ α
          ≤ ∑ _i : ι, (c / (Fintype.card ι : ℝ)) * ‖(v : EuclideanSpace ℝ (Fin d))‖ ^ α :=
            Finset.sum_le_sum fun i _ => hterm i
      _ = (Fintype.card ι : ℝ) * ((c / (Fintype.card ι : ℝ)) * ‖(v : EuclideanSpace ℝ (Fin d))‖ ^ α) := by
            simp
      _ = c * ‖(v : EuclideanSpace ℝ (Fin d))‖ ^ α := by
            field_simp [hd_pos.ne']
  rw [← Real.exp_sum]
  refine Real.exp_le_exp.mpr ?_
  have hneg : ∑ i : ι, -(a * |((bL.repr v i : ℤ) : ℝ)| ^ α) =
      -(∑ i : ι, a * |((bL.repr v i : ℤ) : ℝ)| ^ α) := by simp [Finset.sum_neg_distrib]
  simpa [neg_mul, hneg] using neg_le_neg hsum_le

end FractionalTorusHeatTrace

theorem solution
    (d : ℕ) (hd : 1 ≤ d)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology L] [IsZLattice ℝ L]
    (α c : ℝ) (hα : 0 < α) (hc : 0 < c) :
    Summable (fun v : L =>
      Real.exp (-c * ‖(v : EuclideanSpace ℝ (Fin d))‖ ^ α)) := by
  exact FractionalTorusHeatTrace.summable_exp_neg_mul_norm_rpow_lattice_proof d hd L α c hα hc
