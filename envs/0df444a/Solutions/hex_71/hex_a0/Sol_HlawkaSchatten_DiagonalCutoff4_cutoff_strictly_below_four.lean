-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.cutoff_strictly_below_four
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-27T22:43:47.457914+00:00
-- url     : https://prove2.me/submissions/13240b8c-012a-4c1e-a1c9-5b02be9ac2a1

import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_a5.hex_4e.Def_HlawkaSchatten_DiagonalConstruction_Coordinates
import Definitions.hex_db.hex_77.Def_HlawkaSchatten_DiagonalConstruction_Normalization
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
import Theorems.hex_d2.hex_15.Thm_HlawkaSchatten_DiagonalConstruction_antitoneOn_scalarEnvelope
import Theorems.hex_5c.hex_ab.Thm_HlawkaSchatten_DiagonalConstruction_exists_normalized_failure
import Theorems.hex_6c.hex_a4.Thm_HlawkaSchatten_DiagonalConstruction_normalized_pair_sum_le
import Theorems.hex_6f.hex_78.Thm_HlawkaSchatten_DiagonalCutoff21_complex_least_of_real_three
import Theorems.hex_0e.hex_e0.Thm_HlawkaSchatten_DiagonalCutoff4_cutoff4
import Theorems.hex_42.hex_3b.Thm_HlawkaSchatten_DiagonalCutoff4_distinct_chart_positive
import Theorems.hex_86.hex_23.Thm_HlawkaSchatten_DiagonalCutoff4_nonnegative_of_split_curvature_margins
import Theorems.hex_04.hex_dc.Thm_HlawkaSchatten_DiagonalCutoff4_ordered_main_injective
import Theorems.hex_52.hex_67.Thm_HlawkaSchatten_DiagonalCutoff4_ordered_majorant
import Theorems.hex_cc.hex_9e.Thm_HlawkaSchatten_DiagonalCutoff4_positive_chart_ratio
import Theorems.hex_40.hex_f0.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_box
import Theorems.hex_58.hex_a9.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s0
import Theorems.hex_86.hex_d1.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s1
import Theorems.hex_0c.hex_64.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s2
import Theorems.hex_f9.hex_4b.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s3
import Theorems.hex_6f.hex_c6.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s4
import Theorems.hex_5c.hex_50.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s5
import Theorems.hex_da.hex_bb.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s6
import Theorems.hex_01.hex_24.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s7
import Theorems.hex_4b.hex_41.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s8
import Theorems.hex_ed.hex_fc.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s9
import Theorems.hex_bc.hex_c2.Thm_HlawkaSchatten_DiagonalCutoff6_signed_majorant

/- Portions adapted from the accepted Prove2Me proofs e2a20870, 936285f6, 5be64096 and 80c17568 (Apache-2.0). -/
/- Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa,
bwdaugherty and Yuxuan Xu. All new numerical implications are checked below. -/
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalConstruction

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]

/-- The coordinate `p`-norm is nonnegative. -/
theorem lpNorm_nonneg (p : ℝ) (x : ι → E) : 0 ≤ lpNorm p x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _

/-- The coordinate `p`-norm agrees with the `PiLp` norm. -/
theorem lpNorm_eq_piLp {p : ℝ} (hp : 0 < p) (x : ι → E) :
    lpNorm p x = ‖WithLp.toLp (ENNReal.ofReal p) x‖ := by
  rw [PiLp.norm_eq_sum (by simpa only [ENNReal.toReal_ofReal hp.le] using hp)]
  simp [lpNorm, ENNReal.toReal_ofReal hp.le]

/-- The `p`-norm of zero is zero. -/
@[simp]
theorem lpNorm_zero {p : ℝ} (hp : 0 < p) : lpNorm p (0 : ι → E) = 0 := by
  simp [lpNorm, hp.ne']

/-- The `p`-norm is invariant under negation. -/
@[simp]
theorem lpNorm_neg (p : ℝ) (x : ι → E) : lpNorm p (-x) = lpNorm p x := by
  simp [lpNorm]

/-- Minkowski's inequality for the coordinate `p`-norm. -/
theorem lpNorm_add {p : ℝ} (hp : 1 ≤ p) (x y : ι → E) :
    lpNorm p (x + y) ≤ lpNorm p x + lpNorm p y := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  simpa only [lpNorm_eq_piLp hp0, ← WithLp.toLp_add] using
    norm_add_le (WithLp.toLp (ENNReal.ofReal p) x) (WithLp.toLp (ENNReal.ofReal p) y)

/-- Each coordinate norm is at most the `p`-norm. -/
theorem norm_apply_le_lpNorm {p : ℝ} (hp : 1 ≤ p) (x : ι → E) (i : ι) :
    ‖x i‖ ≤ lpNorm p x := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  rw [lpNorm_eq_piLp hp0]
  exact PiLp.norm_apply_le (WithLp.toLp (ENNReal.ofReal p) x) i

/-- Raising the `p`-norm to the `p`-th power recovers the sum of `p`-th powers. -/
theorem lpNorm_rpow {p : ℝ} (hp : 0 < p) (x : ι → E) :
    lpNorm p x ^ p = ∑ i, ‖x i‖ ^ p := by
  unfold lpNorm
  rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  rw [one_div_mul_cancel hp.ne', Real.rpow_one]

/-- The `p`-norm vanishes iff the vector is zero. -/
theorem lpNorm_eq_zero_iff {p : ℝ} (hp : 0 < p) (x : ι → E) :
    lpNorm p x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hs : (∑ i, ‖x i‖ ^ p) = 0 := by
      rw [← lpNorm_rpow hp x, h, Real.zero_rpow hp.ne']
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i (_ : i ∈ Finset.univ) ↦ Real.rpow_nonneg (norm_nonneg (x i)) p)).mp hs
    funext i
    exact norm_eq_zero.mp ((Real.rpow_eq_zero (norm_nonneg (x i)) hp.ne').mp
      (hi i (Finset.mem_univ i)))
  · rintro rfl
    exact lpNorm_zero hp

/-- A nonzero vector has strictly positive `p`-norm. -/
theorem lpNorm_pos {p : ℝ} (hp : 0 < p) {x : ι → E} (hx : x ≠ 0) :
    0 < lpNorm p x :=
  lt_of_le_of_ne (lpNorm_nonneg p x) (Ne.symm ((lpNorm_eq_zero_iff hp x).not.mpr hx))

/-- The `p`-norm of a constant vector. -/
theorem lpNorm_const {p : ℝ} (hp : 0 < p) (x : E) :
    lpNorm p (fun _ : ι ↦ x) = (Fintype.card ι : ℝ) ^ (1 / p) * ‖x‖ := by
  unfold lpNorm
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _),
    ← Real.rpow_mul (norm_nonneg x), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- The `p`-norm scales homogeneously. -/
theorem lpNorm_smul [NormedSpace ℝ E] {p : ℝ} (hp : 0 < p)
    (c : ℝ) (x : ι → E) : lpNorm p (c • x) = |c| * lpNorm p x := by
  unfold lpNorm
  simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs,
    Real.mul_rpow (abs_nonneg c) (norm_nonneg _), ← Finset.mul_sum]
  rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) _)
    (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg (x i)) _),
    ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- The coordinate `p`-norm is convex for `p ≥ 1`. -/
theorem convexOn_lpNorm [NormedSpace ℝ E] {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (lpNorm p : (ι → E) → ℝ) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb _
  have hp0 := zero_lt_one.trans_le hp
  simpa only [lpNorm_smul hp0, abs_of_nonneg ha, abs_of_nonneg hb, smul_eq_mul]
    using lpNorm_add hp (a • x) (b • y)

/-- The coordinate `p`-norm is continuous. -/
theorem continuous_lpNorm {p : ℝ} (hp : 0 < p) :
    Continuous (lpNorm p : (ι → E) → ℝ) := by
  exact (continuous_finsetSum _ fun i _ ↦
    (continuous_apply i).norm.rpow_const (fun _ ↦ Or.inr hp.le)).rpow_const
      (fun _ ↦ Or.inr (one_div_nonneg.mpr hp.le))

/-- The `p`-norm is at most `n^(1/p) * M` when each coordinate norm is at most `M`. -/
theorem lpNorm_le_card_root_mul {p M : ℝ} (hp : 0 < p) (hM : 0 ≤ M)
    (x : ι → E) (hx : ∀ i, ‖x i‖ ≤ M) :
    lpNorm p x ≤ (Fintype.card ι : ℝ) ^ (1 / p) * M := by
  have hsum : (∑ i, ‖x i‖ ^ p) ≤ (Fintype.card ι : ℝ) * M ^ p := by
    calc
      _ ≤ ∑ _ : ι, M ^ p :=
        Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (norm_nonneg _) (hx i) hp.le
      _ = _ := by simp
  have h := Real.rpow_le_rpow
    (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg (x i)) p)
    hsum (one_div_nonneg.mpr hp.le)
  rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg hM _),
    ← Real.rpow_mul hM, mul_one_div_cancel hp.ne', Real.rpow_one] at h
  exact h

/-- The `p`-norm of real coordinates equals the `p`-norm of their complex embeddings. -/
theorem lpNorm_ofReal (p : ℝ) (x : ι → ℝ) :
    lpNorm p (fun i ↦ (x i : ℂ)) = lpNorm p x := by
  simp [lpNorm]

/-- Appending zero coordinates does not change the `p`-norm. -/
theorem lpNorm_fin_append_zero {p : ℝ} (hp : 0 < p) {n : ℕ}
    (x : Fin n → E) (m : ℕ) :
    lpNorm p (Fin.append x (0 : Fin m → E)) = lpNorm p x := by
  simp [lpNorm, Fin.sum_univ_add, hp.ne']

/-- A Hlawka constant in dimension `n` is also admissible in every lower dimension. -/
theorem hasHlawkaConstant_fin_of_le {p C : ℝ} (hp : 0 < p)
    {m n : ℕ} (hn : m ≤ n)
    (hC : HasHlawkaConstant (lpNorm p : (Fin n → E) → ℝ) C) :
    HasHlawkaConstant (lpNorm p : (Fin m → E) → ℝ) C := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  intro x y z
  have h := hC (Fin.append x (0 : Fin k → E))
    (Fin.append y (0 : Fin k → E)) (Fin.append z (0 : Fin k → E))
  have hadd (u v : Fin m → E) :
      Fin.append u (0 : Fin k → E) + Fin.append v (0 : Fin k → E) =
        Fin.append (u + v) (0 : Fin k → E) := by
    ext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp
  simpa only [tripleGap, pairGapSum, pairGap, hadd, lpNorm_fin_append_zero hp] using h

/-- A Hlawka constant in dimension `n ≥ 3` is admissible in dimension 3. -/
theorem hasHlawkaConstant_fin_three_of_ge {p C : ℝ} (hp : 0 < p)
    {n : ℕ} (hn : 3 ≤ n)
    (hC : HasHlawkaConstant (lpNorm p : (Fin n → E) → ℝ) C) :
    HasHlawkaConstant (lpNorm p : (Fin 3 → E) → ℝ) C :=
  hasHlawkaConstant_fin_of_le hp hn hC

/-- The `p`-norm is invariant under coordinate permutation. -/
theorem lpNorm_comp_equiv {κ : Type*} [Fintype κ]
    (p : ℝ) (x : κ → E) (e : ι ≃ κ) : lpNorm p (x ∘ e) = lpNorm p x := by
  unfold lpNorm
  congr 1
  exact e.sum_comp (fun i ↦ ‖x i‖ ^ p)

/-- The `p`-norm restricted to a subtype equals the full norm when unsupported entries vanish. -/
theorem lpNorm_subtype {p : ℝ} (hp : 0 < p) (x : ι → E)
    (P : ι → Prop) [DecidablePred P] (hx : ∀ i, ¬P i → x i = 0) :
    lpNorm p (fun i : Subtype P ↦ x i.1) = lpNorm p x := by
  unfold lpNorm
  congr 1
  have hzero : (∑ i : {i : ι // ¬P i}, ‖x i.1‖ ^ p) = 0 := by
    exact Finset.sum_eq_zero fun i _ ↦ by simp [hx i.1 i.2, hp.ne']
  rw [← Fintype.sum_subtype_add_sum_subtype P (fun i ↦ ‖x i‖ ^ p), hzero, add_zero]

/-- A Hlawka constant in dimension 3 lifts to any index type of cardinality at most 3. -/
theorem hasHlawkaConstant_of_card_le_three {p C : ℝ} (hp : 0 < p)
    (hcard : Fintype.card ι ≤ 3)
    (hC : HasHlawkaConstant (lpNorm p : (Fin 3 → E) → ℝ) C) :
    HasHlawkaConstant (lpNorm p : (ι → E) → ℝ) C := by
  let e := (Fintype.equivFin ι).symm
  have hf := hasHlawkaConstant_fin_of_le hp hcard hC
  intro x y z
  have h := hf (x ∘ e) (y ∘ e) (z ∘ e)
  have hadd (u v : ι → E) : u ∘ e + v ∘ e = (u + v) ∘ e := rfl
  simpa only [tripleGap, pairGapSum, pairGap, hadd, lpNorm_comp_equiv] using h

/-- The pair deficit is nonneg for `p ≥ 1` by Minkowski. -/
theorem pairGap_nonneg {p : ℝ} (hp : 1 ≤ p) (x y : ι → E) :
    0 ≤ pairGap (lpNorm p) x y := sub_nonneg.mpr (lpNorm_add hp x y)

/-- The sum of pair deficits is nonneg for `p ≥ 1`. -/
theorem pairGapSum_nonneg {p : ℝ} (hp : 1 ≤ p) (x y z : ι → E) :
    0 ≤ pairGapSum (lpNorm p) x y z :=
  add_nonneg (add_nonneg (pairGap_nonneg hp x y) (pairGap_nonneg hp x z))
    (pairGap_nonneg hp y z)

end HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.DiagonalRealBundle
theorem sum3 (f : Fin 3 → ℝ) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∑ l, f l = f i + f j + f k := by
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> ring
theorem lpNorm_eq3 (p : ℝ) (x : Fin 3 → ℝ) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) : lpNorm p x = (|x i| ^ p + |x j| ^ p + |x k| ^ p) ^ (1/p) := by
  unfold lpNorm
  rw [sum3 (fun l ↦ ‖x l‖ ^ p) hij hik hjk]
  simp [Real.norm_eq_abs]
end HlawkaSchatten.DiagonalRealBundle
namespace HlawkaSchatten.DiagonalRealBundle
theorem le_rpow_of_pow_le {x X : ℝ} (hx : 0 ≤ x) (m k : ℕ) (hk : 0 < k)
    (h : X ^ k ≤ x ^ m) : X ≤ x ^ ((m : ℝ) / k) := by
  rcases le_or_gt X 0 with hX | hX
  · exact hX.trans (Real.rpow_nonneg hx _)
  · have e : x ^ ((m : ℝ) / k) = (x ^ m) ^ ((k : ℝ)⁻¹) := by
      rw [div_eq_mul_inv, Real.rpow_mul hx, Real.rpow_natCast]
    rw [e]
    calc X = (X ^ k) ^ ((k : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hX.le hk.ne').symm
      _ ≤ (x ^ m) ^ ((k : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h (by positivity)
theorem rpow_le_of_pow_le {x X : ℝ} (hx : 0 ≤ x) (hX : 0 ≤ X) (m k : ℕ) (hk : 0 < k)
    (h : x ^ m ≤ X ^ k) : x ^ ((m : ℝ) / k) ≤ X := by
  have e : x ^ ((m : ℝ) / k) = (x ^ m) ^ ((k : ℝ)⁻¹) := by
    rw [div_eq_mul_inv, Real.rpow_mul hx, Real.rpow_natCast]
  rw [e]
  calc (x ^ m) ^ ((k : ℝ)⁻¹) ≤ (X ^ k) ^ ((k : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) h (by positivity)
    _ = X := Real.pow_rpow_inv_natCast hX hk.ne'
end HlawkaSchatten.DiagonalRealBundle

set_option autoImplicit false
namespace HlawkaSchatten.DiagonalCutoff12
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators

theorem norm_support {ι : Type*} [Fintype ι] {p q : ℝ}
    (hpq : p.HolderConjugate q) (w x : ι → ℝ)
    (hw : (∑ i, |w i| ^ q) ≤ 1) :
    (∑ i, w i*x i) ≤ lpNorm p x := by
  have h := Real.inner_le_Lp_mul_Lq Finset.univ w x hpq.symm
  have hq : 0 ≤ 1/q := hpq.symm.one_div_nonneg
  have hr := Real.rpow_le_rpow
    (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg (w i)) q) hw hq
  rw [Real.one_rpow] at hr
  have hn := lpNorm_nonneg p x
  have hm := mul_le_mul_of_nonneg_right hr hn
  simpa only [lpNorm, Real.norm_eq_abs, one_mul] using h.trans hm

theorem power12over11_upper {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x^12 ≤ y^11) : x^(12/11 : ℝ) ≤ y := by
  have hr := Real.rpow_le_rpow (pow_nonneg hx 12) h (by norm_num : (0 : ℝ) ≤ 1/11)
  rw [← Real.rpow_natCast x 12, ← Real.rpow_natCast y 11,
    ← Real.rpow_mul hx, ← Real.rpow_mul hy] at hr
  norm_num at hr ⊢
  exact hr

theorem norm_support12 (w v x : Fin 3 → ℝ)
    (hv : ∀ i, 0 ≤ v i) (hp : ∀ i, |w i|^12 ≤ (v i)^11)
    (hs : (∑ i, v i) ≤ 1) : (∑ i, w i*x i) ≤ lpNorm 12 x := by
  apply norm_support (q := 12/11)
    (Real.holderConjugate_iff.mpr (by norm_num))
  exact (Finset.sum_le_sum fun i _ => power12over11_upper (abs_nonneg _) (hv i) (hp i)).trans hs

theorem power_ratio_upper {x y : ℝ} (m n : ℕ) (hn : 0 < n)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x^m ≤ y^n) :
    x^((m : ℝ)/(n : ℝ)) ≤ y := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hr := Real.rpow_le_rpow (pow_nonneg hx m) h (one_div_nonneg.mpr hn0.le)
  rw [← Real.rpow_natCast x m, ← Real.rpow_natCast y n,
    ← Real.rpow_mul hx, ← Real.rpow_mul hy,
    mul_one_div_cancel hn0.ne', Real.rpow_one] at hr
  simpa only [div_eq_mul_inv, one_div, one_mul] using hr

theorem norm_support_interval {p b : ℝ} (hp : 1 < p) (hb : 1 < b)
    (hpb : p ≤ b) (w x : Fin 3 → ℝ)
    (hw1 : ∀ i, |w i| ≤ 1)
    (hw : (∑ i, |w i|^(b/(b-1))) ≤ 1) :
    (∑ i, w i*x i) ≤ lpNorm p x := by
  have hqp : b/(b-1) ≤ p/(p-1) := by
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith
  have hq0 : 0 ≤ b/(b-1) := div_nonneg (by linarith) (by linarith)
  apply norm_support (q := p/(p-1))
    ((Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl)
  apply le_trans _ hw
  exact Finset.sum_le_sum fun i _ => Real.rpow_le_rpow_of_exponent_ge'
    (abs_nonneg _) (hw1 i) hq0 hqp

theorem norm_support_interval_cert {p b : ℝ} (m n : ℕ) (hn : 0 < n)
    (hp : 1 < p) (hb : 1 < b) (hpb : p ≤ b)
    (hconj : b/(b-1) = (m : ℝ)/(n : ℝ))
    (w v x : Fin 3 → ℝ) (hw1 : ∀ i, |w i| ≤ 1) (hv : ∀ i, 0 ≤ v i)
    (hpowers : ∀ i, |w i|^m ≤ (v i)^n) (hs : (∑ i, v i) ≤ 1) :
    (∑ i, w i*x i) ≤ lpNorm p x := by
  apply norm_support_interval hp hb hpb w x hw1
  rw [hconj]
  exact (Finset.sum_le_sum fun i _ =>
    power_ratio_upper m n hn (abs_nonneg _) (hv i) (hpowers i)).trans hs

end HlawkaSchatten.DiagonalCutoff12


set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators
namespace HlawkaSchatten.DiagonalCutoff6




theorem total_eq (X : Fin 3 → Fin 3 → ℝ) : total X = X 0+X 1+X 2 := by
  simp [total,Fin.sum_univ_three]
theorem pair0 (X : Fin 3 → Fin 3 → ℝ) : pair X 0 = X 1+X 2 := by
  rw [pair,total_eq];abel
theorem pair1 (X : Fin 3 → Fin 3 → ℝ) : pair X 1 = X 0+X 2 := by
  rw [pair,total_eq];abel
theorem pair2 (X : Fin 3 → Fin 3 → ℝ) : pair X 2 = X 0+X 1 := by
  rw [pair,total_eq];abel


theorem oriented_frame {p q k d : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    (h : RelativeOrientedData p q k d X) : Frame p k (3*q) d X := by
  constructor
  · simpa [Fin.sum_univ_three] using h.sum
  · simpa [total_eq] using h.norm_le_total
  · simpa [total_eq] using h.total_one
  · simpa [total_eq] using h.total_cap.le
  · intro i;fin_cases i
    · simpa [pair0] using h.main0
    · simpa [pair1] using h.main1
    · simpa [pair2] using h.main2
  · intro i h';fin_cases i
    · simpa [pair0] using h.max0 h'
    · simpa [pair1] using h.max1 h'
    · simpa [pair2] using h.max2 h'
  · simpa [total_eq,Fin.sum_univ_three,pair0,pair1,pair2] using h.linear_failure

theorem total_relabel (e : Equiv.Perm (Fin 3)) (X : Fin 3 → Fin 3 → ℝ) :
    total (relabel e X) = total X ∘ e := by
  ext h
  simp only [total,Finset.sum_apply,relabel,Function.comp_apply]
  exact Equiv.sum_comp e (fun j => X j (e h))

theorem pair_relabel (e : Equiv.Perm (Fin 3)) (X : Fin 3 → Fin 3 → ℝ) (i : Fin 3) :
    pair (relabel e X) i = pair X (e i) ∘ e := by
  ext h
  simp [pair,total_relabel,relabel]

theorem frame_relabel {p k A d : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    (h : Frame p k A d X) (e : Equiv.Perm (Fin 3)) : Frame p k A d (relabel e X) := by
  have hr (j : Fin 3) : lpNorm p (relabel e X j) = lpNorm p (X (e j)) :=
    lpNorm_comp_equiv p (X (e j)) e
  have ht : lpNorm p (total (relabel e X)) = lpNorm p (total X) := by
    rw [total_relabel,lpNorm_comp_equiv]
  have hp (i : Fin 3) : lpNorm p (pair (relabel e X) i) = lpNorm p (pair X (e i)) := by
    rw [pair_relabel,lpNorm_comp_equiv]
  constructor
  · simp_rw [hr];rw [Equiv.sum_comp e (fun j => lpNorm p (X j))];exact h.sum
  · intro j;rw [hr,ht];exact h.row_total (e j)
  · rw [ht];exact h.total_one
  · rw [ht];exact h.total_cap
  · intro i;rw [hp,pair_relabel];exact h.main (e i)
  · intro i j;rw [pair_relabel];exact h.maximal (e i) (e j)
  · simp_rw [ht,hp];rw [Equiv.sum_comp e (fun i => lpNorm p (pair X i))];exact h.linear_failure

theorem frame_box_of_base {p k A d ell u v w rho : ℝ}
    (base : ∀ X : Fin 3 → Fin 3 → ℝ, Frame p k A d X →
      (∀ i h, i ≠ h → 0 ≤ pair X i h) →
      (∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i) →
      -u ≤ X 0 0 ∧ X 0 0 ≤ -ell ∧ v ≤ X 0 1 ∧ X 0 1 ≤ w)
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p k A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i) :
    ∀ j i, if j=i then -u ≤ X j i ∧ X j i ≤ -ell else v ≤ X j i ∧ X j i ≤ w := by
  have permuted (e : Equiv.Perm (Fin 3)) :
      -u ≤ X (e 0) (e 0) ∧ X (e 0) (e 0) ≤ -ell ∧
      v ≤ X (e 0) (e 1) ∧ X (e 0) (e 1) ≤ w := by
    apply base (relabel e X) (frame_relabel hX e)
    · intro i j hij
      rw [pair_relabel]
      exact hsign (e i) (e j) (e.injective.ne hij)
    · intro i j hij
      rw [pair_relabel]
      exact hratio (e i) (e j) (e.injective.ne hij)
  have h0 := permuted (Equiv.refl (Fin 3))
  have h01 := permuted (Equiv.swap (0 : Fin 3) 1)
  have h02 := permuted (Equiv.swap (0 : Fin 3) 2)
  have h12 := permuted (Equiv.swap (1 : Fin 3) 2)
  have h120 := permuted ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1))
  have h201 := permuted ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2))
  norm_num [Equiv.swap_apply_def] at h0 h01 h02 h12 h120 h201
  intro j i
  fin_cases j <;> fin_cases i <;> simp only [ite_true,ite_false]
  · exact ⟨h0.1,h0.2.1⟩
  · exact h0.2.2
  · exact h12.2.2
  · exact h01.2.2
  · exact ⟨h01.1,h01.2.1⟩
  · exact h120.2.2
  · exact h201.2.2
  · exact h02.2.2
  · exact ⟨h02.1,h02.2.1⟩

theorem frame_ratio_of_base {p k A d rho R : ℝ}
    (base : ∀ X : Fin 3 → Fin 3 → ℝ, Frame p k A d X →
      (∀ i h, i ≠ h → 0 ≤ pair X i h) →
      (∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i) →
      pair X 0 1 ≤ R*pair X 0 0)
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p k A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i) :
    ∀ i h, i ≠ h → |pair X i h| ≤ R*pair X i i := by
  have permuted (e : Equiv.Perm (Fin 3)) :
      pair X (e 0) (e 1) ≤ R*pair X (e 0) (e 0) := by
    have hh := base (relabel e X) (frame_relabel hX e)
      (fun i j hij => by rw [pair_relabel];exact hsign (e i) (e j) (e.injective.ne hij))
      (fun i j hij => by rw [pair_relabel];exact hratio (e i) (e j) (e.injective.ne hij))
    simpa only [pair_relabel,Function.comp_apply] using hh
  have h0 := permuted (Equiv.refl (Fin 3))
  have h01 := permuted (Equiv.swap (0 : Fin 3) 1)
  have h02 := permuted (Equiv.swap (0 : Fin 3) 2)
  have h12 := permuted (Equiv.swap (1 : Fin 3) 2)
  have h120 := permuted ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1))
  have h201 := permuted ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2))
  norm_num [Equiv.swap_apply_def] at h0 h01 h02 h12 h120 h201
  intro i j hij
  rw [abs_of_nonneg (hsign i j hij)]
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals first | exact h0 | exact h01 | exact h02 | exact h12 | exact h120 | exact h201

end HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators
namespace HlawkaSchatten.DiagonalCutoff6


theorem pair_eq_of_distinct (X : Fin 3 → Fin 3 → ℝ) (i j l : Fin 3)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) : pair X i = X j+X l := by
  fin_cases i <;> fin_cases j <;> fin_cases l <;> try contradiction
  all_goals first
    | exact pair0 X
    | exact (pair0 X).trans (add_comm _ _)
    | exact pair1 X
    | exact (pair1 X).trans (add_comm _ _)
    | exact pair2 X
    | exact (pair2 X).trans (add_comm _ _)

theorem frame_linear_data {p k A d : ℝ} (hp : 1 ≤ p) (X : Fin 3 → Fin 3 → ℝ)
    (h : Frame p k A d X) :
    LinearData k A d X (fun j => lpNorm p (X j))
      (fun i => lpNorm p (pair X i)) (lpNorm p (total X)) := by
  have hn (j : Fin 3) := lpNorm_nonneg p (X j)
  have hs : lpNorm p (X 0)+lpNorm p (X 1)+lpNorm p (X 2)=3 := by
    simpa [Fin.sum_univ_three] using h.sum
  constructor
  · exact hs
  · exact hn
  · exact h.row_total
  · exact h.total_one
  · exact h.total_cap
  · intro j i;exact abs_le.mp (norm_apply_le_lpNorm hp (X j) i)
  · intro i;simpa [total_eq] using abs_le.mp (norm_apply_le_lpNorm hp (total X) i)
  · intro i;exact lpNorm_nonneg p (pair X i)
  · intro i;fin_cases i
    · change lpNorm p (pair X 0) ≤ 3-lpNorm p (X 0)
      rw [pair0];linarith only [lpNorm_add hp (X 1) (X 2),hs]
    · change lpNorm p (pair X 1) ≤ 3-lpNorm p (X 1)
      rw [pair1];linarith only [lpNorm_add hp (X 0) (X 2),hs]
    · change lpNorm p (pair X 2) ≤ 3-lpNorm p (X 2)
      rw [pair2];linarith only [lpNorm_add hp (X 0) (X 1),hs]
  · exact h.main
  · exact h.maximal
  · intro i
    have hh := lpNorm_add hp (total X) (-X i)
    simpa [pair,sub_eq_add_neg] using hh
  · intro i
    have hh := lpNorm_add hp (pair X i) (X i)
    simpa [pair] using hh
  · intro i j l hij hil hjl
    rw [pair_eq_of_distinct X i j l hij hil hjl]
    have hh := lpNorm_add hp (X j+X l) (-X l)
    have he : X j+X l+-X l = X j := by abel
    rw [he,lpNorm_neg] at hh
    linarith
  · simpa [Fin.sum_univ_three] using h.linear_failure

theorem linear_data_bounds {k A d T : ℝ} {X : Fin 3 → Fin 3 → ℝ} {N P : Fin 3 → ℝ}
    (h : LinearData k A d X N P T) (hA : A ≤ 3) :
    (∀ j i, -3 ≤ X j i ∧ X j i ≤ 3) ∧
    (∀ j, -3 ≤ N j ∧ N j ≤ 3) ∧ (∀ i, -3 ≤ P i ∧ P i ≤ 3) ∧ (-3 ≤ T ∧ T ≤ 3) := by
  have hN (j : Fin 3) : 0 ≤ N j ∧ N j ≤ 3 := by
    refine ⟨h.Nnonneg j,?_⟩
    exact ((h.Ntotal j).trans h.Tcap).trans hA
  refine ⟨?_,?_,?_,?_⟩
  · intro j i;have hc := h.coord j i;have hn := hN j;constructor <;> linarith
  · intro j;have hn := hN j;constructor <;> linarith
  · intro i;have hn := hN i;have ht := h.Ptriangle i
    have hz := h.Pnonneg i;constructor <;> linarith
  · constructor <;> linarith only [h.Tone,h.Tcap,hA]

theorem positive_pair_majorant {p a rho alpha : ℝ}
    (hp : 1 ≤ p) (ha : 0 < a) (hap : a ≤ p)
    (hrho : 0 < rho) (hrho1 : rho ≤ 1) (halpha : 0 ≤ alpha)
    (hc1 : 1+rho^a ≤ (1+alpha*rho)^a)
    (hc2 : 1+2*rho^a ≤ (1+2*alpha*rho)^a)
    (X : Fin 3 → Fin 3 → ℝ)
    (hm : ∀ i, 0 ≤ pair X i i)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i)
    (i j l : Fin 3) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    lpNorm p (pair X i) ≤ pair X i i+alpha*(pair X i j+pair X i l) := by
  rw [HlawkaSchatten.DiagonalRealBundle.lpNorm_eq3 p _ hij hil hjl]
  have hh := signed_majorant hp ha hap hrho hrho1 halpha hc1 hc2 (hm i)
    (hratio i j hij) (hratio i l hil)
  simpa only [abs_of_nonneg (hsign i j hij),abs_of_nonneg (hsign i l hil)] using hh

theorem frame_weaken {p k A d k' A' d' : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    (hp : 1 ≤ p) (h : Frame p k A d X) (hk : k' ≤ k) (hA : A ≤ A') (hd : d' ≤ d) :
    Frame p k' A' d' X := by
  have f := frame_linear_data hp X h
  have hs : (∑ i, lpNorm p (pair X i)) ≤ 6 := by
    rw [Fin.sum_univ_three]
    have hh := f.sum
    linarith only [f.Ptriangle 0,f.Ptriangle 1,f.Ptriangle 2,hh]
  constructor
  · exact h.sum
  · exact h.row_total
  · exact h.total_one
  · exact h.total_cap.trans hA
  · intro i
    exact (mul_le_mul_of_nonneg_right hd (lpNorm_nonneg p (pair X i))).trans (h.main i)
  · exact h.maximal
  · have hh := mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hs)
    linarith only [hh,h.linear_failure]

end HlawkaSchatten.DiagonalCutoff6
set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4
theorem raw_linear_data {p k A : ℝ} (hp : 1 ≤ p) (X : Fin 3 → Fin 3 → ℝ)
    (h : RawFrame p k A X) :
    RawLinearData k A X (fun j => lpNorm p (X j))
      (fun i => lpNorm p (pair X i)) (lpNorm p (total X)) := by
  have hn (j : Fin 3) := lpNorm_nonneg p (X j)
  have hs : lpNorm p (X 0)+lpNorm p (X 1)+lpNorm p (X 2)=3 := by
    simpa [Fin.sum_univ_three] using h.sum
  constructor
  · exact hs
  · exact hn
  · exact h.row_total
  · exact h.total_one
  · exact h.total_cap
  · intro j i;exact abs_le.mp (norm_apply_le_lpNorm hp (X j) i)
  · intro i;simpa [total_eq] using abs_le.mp (norm_apply_le_lpNorm hp (total X) i)
  · intro i;exact lpNorm_nonneg p (pair X i)
  · intro i;fin_cases i
    · change lpNorm p (pair X 0) ≤ 3-lpNorm p (X 0)
      rw [pair0];linarith only [lpNorm_add hp (X 1) (X 2),hs]
    · change lpNorm p (pair X 1) ≤ 3-lpNorm p (X 1)
      rw [pair1];linarith only [lpNorm_add hp (X 0) (X 2),hs]
    · change lpNorm p (pair X 2) ≤ 3-lpNorm p (X 2)
      rw [pair2];linarith only [lpNorm_add hp (X 0) (X 1),hs]
  · intro i
    have hh := lpNorm_add hp (total X) (-X i)
    simpa [pair,sub_eq_add_neg] using hh
  · intro i
    have hh := lpNorm_add hp (pair X i) (X i)
    simpa [pair] using hh
  · intro i j l hij hil hjl
    rw [pair_eq_of_distinct X i j l hij hil hjl]
    have hh := lpNorm_add hp (X j+X l) (-X l)
    have he : X j+X l+-X l = X j := by abel
    rw [he,lpNorm_neg] at hh
    linarith
  · simpa [Fin.sum_univ_three] using h.linear_failure

theorem raw_linear_data_bounds {k A T : ℝ} {X : Fin 3 → Fin 3 → ℝ} {N P : Fin 3 → ℝ}
    (h : RawLinearData k A X N P T) (hA : A ≤ 3) :
    (∀ j i, -3 ≤ X j i ∧ X j i ≤ 3) ∧
    (∀ j, -3 ≤ N j ∧ N j ≤ 3) ∧ (∀ i, -3 ≤ P i ∧ P i ≤ 3) ∧ (-3 ≤ T ∧ T ≤ 3) := by
  have hN (j : Fin 3) : 0 ≤ N j ∧ N j ≤ 3 := by
    refine ⟨h.Nnonneg j,?_⟩
    exact ((h.Ntotal j).trans h.Tcap).trans hA
  refine ⟨?_,?_,?_,?_⟩
  · intro j i;have hc := h.coord j i;have hn := hN j;constructor <;> linarith
  · intro j;have hn := hN j;constructor <;> linarith
  · intro i;have hn := hN i;have ht := h.Ptriangle i
    have hz := h.Pnonneg i;constructor <;> linarith
  · constructor <;> linarith only [h.Tone,h.Tcap,hA]



theorem abs_signValue (b : Bool) : |signValue b|=1 := by
  cases b <;> norm_num [signValue]

theorem abs_signedPair (X : Fin 3 → Fin 3 → ℝ) (signs : Fin 3 → Fin 3 → Bool) (i h : Fin 3) :
    |signedPair X signs i h|=|pair X i h| := by
  simp [signedPair,abs_mul,abs_signValue]

theorem chart_majorant {p k A d a rho alpha beta : ℝ}
    (hp : 1 ≤ p) (ha : 0 < a) (hap : a ≤ p)
    (hrho : 0 < rho) (hrho1 : rho ≤ 1) (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta)
    (hcorner1 : 1+rho^a ≤ (1+alpha*rho)^a)
    (hcorner2 : 1+2*rho^a ≤ (1+(alpha+beta)*rho)^a)
    (X : Fin 3 → Fin 3 → ℝ) (orders : Fin 3 → Fin 3 → Fin 3)
    (signs : Fin 3 → Fin 3 → Bool) (hX : OrderedChart p k A d X orders signs)
    (i : Fin 3)
    (hratio : signedPair X signs i (orders i 1) ≤ rho*signedPair X signs i (orders i 0)) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0)+
      alpha*signedPair X signs i (orders i 1)+beta*signedPair X signs i (orders i 2) := by
  obtain ⟨h2,h21,h10⟩ := hX.ordered i
  have h1 : 0 ≤ signedPair X signs i (orders i 1) := h2.trans h21
  have h0 : 0 ≤ signedPair X signs i (orders i 0) := h1.trans h10
  have hh := ordered_majorant (M := signedPair X signs i (orders i 0))
    (u := signedPair X signs i (orders i 1)) (v := signedPair X signs i (orders i 2)) hp ha hap hrho hrho1 halpha hbeta hcorner1 hcorner2 h0
    (by simpa only [abs_of_nonneg h1,abs_of_nonneg h2] using h21)
    (by simpa only [abs_of_nonneg h1] using hratio)
  have he := HlawkaSchatten.DiagonalRealBundle.lpNorm_eq3 p (pair X i)
    (i := orders i 0) (j := orders i 1) (k := orders i 2)
    ((hX.permutation i).1.ne (by decide)) ((hX.permutation i).1.ne (by decide))
    ((hX.permutation i).1.ne (by decide))
  rw [he]
  calc
    _ ≤ signedPair X signs i (orders i 0)+alpha*|signedPair X signs i (orders i 1)|+
        beta*|signedPair X signs i (orders i 2)| := by
      simpa only [abs_signedPair] using hh
    _ = _ := by rw [abs_of_nonneg h1,abs_of_nonneg h2]

end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
namespace HlawkaSchatten.DiagonalCutoff4

theorem rational_powers_le (a b c d m n : ℕ) (hb : 0 < b) (hd : 0 < d)
    (h : a^m*d^n ≤ c^n*b^m) :
    ((a : ℝ)/b)^m ≤ ((c : ℝ)/d)^n := by
  rw [div_pow,div_pow]
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  apply (div_le_div_iff₀ (pow_pos hb' m) (pow_pos hd' n)).mpr
  exact_mod_cast h

theorem rectangle_budgets {a lo hi c alpha pl ph : ℝ}
    (hl : lo^a ≤ pl) (hh : hi^a ≤ ph)
    (h00 : 1+2*pl ≤ (c+2*alpha*lo)^a)
    (h10 : 1+ph+pl ≤ (c+alpha*(hi+lo))^a)
    (h11 : 1+2*ph ≤ (c+2*alpha*hi)^a) :
    1+2*lo^a ≤ (c+2*alpha*lo)^a ∧
    1+hi^a+lo^a ≤ (c+alpha*(hi+lo))^a ∧
    1+2*hi^a ≤ (c+2*alpha*hi)^a := by
  constructor
  · linarith only [hl,h00]
  constructor
  · linarith only [hl,hh,h10]
  · linarith only [hh,h11]

theorem sum_two_bounds {x y X Y z : ℝ} (hx : x ≤ X) (hy : y ≤ Y)
    (hz : X+2*Y ≤ z) : x+2*y ≤ z := by
  linarith only [hx,hy,hz]

theorem three_bounds {x X : ℝ} (hx : x ≤ X) (hX : 3*X ≤ 1) : x+x+x ≤ 1 := by
  linarith only [hx,hX]

end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalCutoff4
namespace HlawkaSchatten.DiagonalConstruction
variable {ι : Type*} [Fintype ι]
theorem hlawkaDeficit_eq (p K : ℝ) (x y z : ι → ℝ) :
    hlawkaDeficit p K x y z =
      K * pairGapSum (lpNorm p) x y z - tripleGap (lpNorm p) x y z := by
  unfold hlawkaDeficit pairGapSum pairGap tripleGap
  ring
end HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.DiagonalFailureBundle.Failure
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
section Deficit
variable {ι : Type*} [Fintype ι]

theorem hlawkaDeficit_eq (p K : ℝ) (x y z : ι → ℝ) :
    hlawkaDeficit p K x y z =
      K * pairGapSum (lpNorm p) x y z - tripleGap (lpNorm p) x y z := by
  unfold hlawkaDeficit pairGapSum pairGap tripleGap
  ring

theorem hlawkaDeficit_swap_left (p K : ℝ) (x y z : ι → ℝ) :
    hlawkaDeficit p K y x z = hlawkaDeficit p K x y z := by
  simp only [hlawkaDeficit, add_comm, add_left_comm, add_assoc]

theorem hlawkaDeficit_swap_right (p K : ℝ) (x y z : ι → ℝ) :
    hlawkaDeficit p K x z y = hlawkaDeficit p K x y z := by
  simp only [hlawkaDeficit, add_comm, add_left_comm, add_assoc]

theorem hlawkaDeficit_smul {p : ℝ} (hp : 0 < p) (K c : ℝ) (x y z : ι → ℝ) :
    hlawkaDeficit p K (c • x) (c • y) (c • z) = |c| * hlawkaDeficit p K x y z := by
  simp only [hlawkaDeficit, ← smul_add, lpNorm_smul hp]
  ring

theorem scalarEnvelopeRoot_lt_one {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (hq1 : q < 1) :
    scalarEnvelopeRoot p q < 1 := by
  have hpow : q ^ p < 1 := by
    simpa only [Real.one_rpow] using Real.rpow_lt_rpow hq hq1 hp
  have hbase : 0 ≤ (1 + q ^ p) / 2 := by positivity
  have hroot := Real.rpow_lt_rpow hbase (show (1 + q ^ p) / 2 < 1 by linarith)
    (one_div_pos.mpr hp)
  simpa only [Real.one_rpow, scalarEnvelopeRoot] using hroot

theorem scalarEnvelope_denominator_pos {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (hq1 : q < 1) :
    0 < 2 * (1 - scalarEnvelopeRoot p q) := by
  have h := scalarEnvelopeRoot_lt_one hp hq hq1
  linarith

theorem failure_ne_zero {p K : ℝ} (hp : 1 ≤ p) (hK : 1 ≤ K)
    (x y z : ι → ℝ) (hf : hlawkaDeficit p K x y z < 0) :
    x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 := by
  have hfirst (u v w : ι → ℝ) (h : hlawkaDeficit p K u v w < 0) : u ≠ 0 := by
    intro hu
    subst u
    simp only [hlawkaDeficit, lpNorm_zero (zero_lt_one.trans_le hp), zero_add] at h
    have ht := lpNorm_add hp v w
    have hm := mul_nonneg (sub_nonneg.mpr hK)
      (show 0 ≤ lpNorm p v + lpNorm p w - lpNorm p (v + w) by linarith)
    nlinarith
  refine ⟨hfirst x y z hf, hfirst y x z ?_, hfirst z x y ?_⟩
  · rwa [hlawkaDeficit_swap_left]
  · rwa [hlawkaDeficit_swap_left, hlawkaDeficit_swap_right]

theorem normalized_failure_total_lt_one {p K : ℝ} (hp : 1 ≤ p) (hK : 0 ≤ K)
    (x y z : ι → ℝ) (hS : lpNorm p x + lpNorm p y + lpNorm p z = 1)
    (hf : hlawkaDeficit p K x y z < 0) : lpNorm p (x + y + z) < 1 := by
  rw [hlawkaDeficit_eq, tripleGap, hS] at hf
  have hprod := mul_nonneg hK (pairGapSum_nonneg hp x y z)
  linarith

theorem normalized_failure_ratio_lt_envelope {p K : ℝ} (hp : 1 < p) (hK : 1 ≤ K)
    (x y z : ι → ℝ) (hS : lpNorm p x + lpNorm p y + lpNorm p z = 1)
    (hf : hlawkaDeficit p K x y z < 0) :
    K < scalarEnvelope p (lpNorm p (x + y + z)) := by
  have hp0 := zero_lt_one.trans hp
  have hn := failure_ne_zero hp.le hK x y z hf
  have hq0 := lpNorm_nonneg p (x + y + z)
  have hq1 := normalized_failure_total_lt_one hp.le (by linarith) x y z hS hf
  have hP := normalized_pair_sum_le hp x y z hn.1 hn.2.1 hn.2.2 hS
  have hden := scalarEnvelope_denominator_pos hp0 hq0 hq1
  have hgap : 2 * (1 - scalarEnvelopeRoot p (lpNorm p (x + y + z))) ≤
      pairGapSum (lpNorm p) x y z := by
    dsimp only [pairGapSum, pairGap]
    linarith
  have hgap0 : 0 < pairGapSum (lpNorm p) x y z := hden.trans_le hgap
  have hR : K < (1 - lpNorm p (x + y + z)) / pairGapSum (lpNorm p) x y z := by
    rw [lt_div_iff₀ hgap0]
    rw [hlawkaDeficit_eq, tripleGap, hS] at hf
    linarith
  exact hR.trans_le (div_le_div_of_nonneg_left (by linarith) hden hgap)

/-- The envelope hypothesis at `q` confines the normalized total below `q`. -/
theorem normalized_failure_total_lt_q {p K q : ℝ} (hp : 1 < p) (hK : 1 ≤ K)
    (hq0 : 0 < q) (hq1 : q < 1) (henvelope : scalarEnvelope p q < K)
    (x y z : ι → ℝ) (hS : lpNorm p x + lpNorm p y + lpNorm p z = 1)
    (hf : hlawkaDeficit p K x y z < 0) :
    lpNorm p (x + y + z) < q := by
  have hT1 := normalized_failure_total_lt_one hp.le (by linarith) x y z hS hf
  have henv := normalized_failure_ratio_lt_envelope hp hK x y z hS hf
  by_contra hn
  have hle : q ≤ lpNorm p (x + y + z) := le_of_not_gt hn
  have hm := antitoneOn_scalarEnvelope hp.le
    (show q ∈ Set.Ico 0 1 from ⟨hq0.le, hq1⟩)
    (show lpNorm p (x + y + z) ∈ Set.Ico 0 1 from ⟨lpNorm_nonneg p _, hT1⟩) hle
  linarith

end Deficit

/-- Scaled normalization: singleton norms sum to 3, each at most the total,
and the total is below `3q`. -/
theorem scaled_failure {p K q : ℝ} (hp : 1 < p) (hK : 1 ≤ K)
    (hq0 : 0 < q) (hq1 : q < 1) (henvelope : scalarEnvelope p q < K)
    (x y z : Fin 3 → ℝ) (hf : hlawkaDeficit p K x y z < 0) :
    ∃ x y z : Fin 3 → ℝ, hlawkaDeficit p K x y z < 0 ∧
      lpNorm p x + lpNorm p y + lpNorm p z = 3 ∧
      lpNorm p x ≤ lpNorm p (x + y + z) ∧
      lpNorm p y ≤ lpNorm p (x + y + z) ∧
      lpNorm p z ≤ lpNorm p (x + y + z) ∧
      lpNorm p (x + y + z) < 3 * q := by
  have hp0 : 0 < p := by linarith
  obtain ⟨x, y, z, hf, hS, hxT, hyT, hzT⟩ := exists_normalized_failure hp0 hK x y z hf
  have hT := normalized_failure_total_lt_q hp hK hq0 hq1 henvelope x y z hS hf
  have h3 : |(3 : ℝ)| = 3 := abs_of_pos (by norm_num)
  have hsum : (3 : ℝ) • x + (3 : ℝ) • y + (3 : ℝ) • z = (3 : ℝ) • (x + y + z) := by
    rw [smul_add, smul_add]
  refine ⟨(3 : ℝ) • x, (3 : ℝ) • y, (3 : ℝ) • z, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hlawkaDeficit_smul hp0, h3]
    linarith
  · rw [lpNorm_smul hp0, lpNorm_smul hp0, lpNorm_smul hp0, h3]
    linarith
  · rw [hsum, lpNorm_smul hp0, lpNorm_smul hp0, h3]
    linarith
  · rw [hsum, lpNorm_smul hp0, lpNorm_smul hp0, h3]
    linarith
  · rw [hsum, lpNorm_smul hp0, lpNorm_smul hp0, h3]
    linarith
  · rw [hsum, lpNorm_smul hp0, h3]
    linarith


end HlawkaSchatten.DiagonalFailureBundle.Failure
namespace HlawkaSchatten.DiagonalFailureBundle
theorem orient_add (e : Equiv.Perm (Fin 3)) (s x y : Fin 3 → ℝ) :
    orient e s (x + y) = orient e s x + orient e s y := by
  ext i
  exact mul_add _ _ _
theorem lpNorm_orient (p : ℝ) (e : Equiv.Perm (Fin 3)) (s x : Fin 3 → ℝ)
    (hs : ∀ i, |s i| = 1) : lpNorm p (orient e s x) = lpNorm p x := by
  calc
    _ = lpNorm p (x ∘ e) := by simp [lpNorm, orient, hs, Real.norm_eq_abs]
    _ = _ := lpNorm_comp_equiv p x e
theorem hlawkaDeficit_orient (p K : ℝ) (e : Equiv.Perm (Fin 3)) (s x y z : Fin 3 → ℝ)
    (hs : ∀ i, |s i| = 1) :
    hlawkaDeficit p K (orient e s x) (orient e s y) (orient e s z) =
      hlawkaDeficit p K x y z := by
  simp only [hlawkaDeficit, ← orient_add, lpNorm_orient p e s _ hs]
end HlawkaSchatten.DiagonalFailureBundle
namespace HlawkaSchatten.DiagonalCutoff8
theorem norm_le_three_root_max {p : ℝ} (hp : 0 < p) (x : Fin 3 → ℝ)
    (i : Fin 3) (hi : ∀ j, |x j| ≤ |x i|) :
    lpNorm p x ≤ (3 : ℝ) ^ (1 / p) * |x i| := by
  have hsum : (∑ j, |x j| ^ p) ≤ 3 * |x i| ^ p := by
    calc
      _ ≤ ∑ _ : Fin 3, |x i| ^ p :=
        Finset.sum_le_sum fun j _ ↦ Real.rpow_le_rpow (abs_nonneg _) (hi j) hp.le
      _ = _ := by simp
  have h := Real.rpow_le_rpow
    (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg (x j)) p)
    hsum (one_div_nonneg.mpr hp.le)
  rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul (abs_nonneg (x i)), mul_one_div_cancel hp.ne', Real.rpow_one] at h
  simpa only [lpNorm, Real.norm_eq_abs] using h
end HlawkaSchatten.DiagonalCutoff8
namespace HlawkaSchatten.DiagonalRealBundle
theorem exists_ordered_indices (a : Fin 3 → ℝ) :
    ∃ j k l : Fin 3, j ≠ k ∧ j ≠ l ∧ k ≠ l ∧ a k ≤ a l ∧ a l ≤ a j := by
  by_cases h01 : a 0 ≤ a 1
  · by_cases h12 : a 1 ≤ a 2
    · exact ⟨2, 0, 1, by decide, by decide, by decide, h01, h12⟩
    · by_cases h02 : a 0 ≤ a 2
      · exact ⟨1, 0, 2, by decide, by decide, by decide, h02, le_of_not_ge h12⟩
      · exact ⟨1, 2, 0, by decide, by decide, by decide, le_of_not_ge h02, h01⟩
  · by_cases h02 : a 0 ≤ a 2
    · exact ⟨2, 1, 0, by decide, by decide, by decide, le_of_not_ge h01, h02⟩
    · by_cases h12 : a 1 ≤ a 2
      · exact ⟨0, 1, 2, by decide, by decide, by decide, h12, le_of_not_ge h02⟩
      · exact ⟨0, 2, 1, by decide, by decide, by decide, le_of_not_ge h12, le_of_not_ge h01⟩
end HlawkaSchatten.DiagonalRealBundle

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalRealBundle
open HlawkaSchatten.DiagonalFailureBundle
namespace HlawkaSchatten.DiagonalCutoff4

theorem exists_raw_failure {p q k : ℝ} (hp : 1 < p)
    (hq0 : 0 < q) (hq1 : q < 1) (hk : 1 ≤ k)
    (hlinear : k < cyclicConstant p) (henvelope : scalarEnvelope p q < cyclicConstant p)
    (x y z : Fin 3 → ℝ) (hf : hlawkaDeficit p (cyclicConstant p) x y z < 0) :
    ∃ X : Fin 3 → Fin 3 → ℝ, RawFrame p k (3*q) X ∧
      tripleDeficit p (cyclicConstant p) X < 0 := by
  obtain ⟨x,y,z,hf,hS,hxT,hyT,hzT,hTq⟩ :=
    Failure.scaled_failure hp (by linarith) hq0 (by linarith) henvelope x y z hf
  have hG0 := pairGapSum_nonneg hp.le x y z
  have hG : k*pairGapSum (lpNorm p) x y z+lpNorm p (x+y+z) < 3 := by
    have h := hf
    rw [hlawkaDeficit_eq,tripleGap,hS] at h
    have hmul := mul_le_mul_of_nonneg_right hlinear.le hG0
    linarith
  have hfail : lpNorm p (x+y+z)-k*(lpNorm p (y+z)+lpNorm p (x+z)+lpNorm p (x+y)) ≤ 3-6*k := by
    dsimp only [pairGapSum,pairGap] at hG
    nlinarith only [hG,congrArg (fun s : ℝ => k*s) hS]
  refine ⟨![x,y,z],?_,?_⟩
  · constructor
    · simpa [Fin.sum_univ_three] using hS
    · intro i
      fin_cases i
      · simpa [total_eq] using hxT
      · simpa [total_eq] using hyT
      · simpa [total_eq] using hzT
    · simp [total_eq]
      linarith only [hxT,hyT,hzT,hS]
    · simpa [total_eq] using hTq.le
    · simpa [total_eq,pair0,pair1,pair2,Fin.sum_univ_three] using hfail
  · exact hf

theorem signedPair_choose (X : Fin 3 → Fin 3 → ℝ) (i h : Fin 3) :
    signedPair X (fun i h => decide (0 ≤ pair X i h)) i h = |pair X i h| := by
  by_cases hh : 0 ≤ pair X i h
  · simp [signedPair,signValue,hh,abs_of_nonneg hh]
  · simp [signedPair,signValue,hh,abs_of_neg (lt_of_not_ge hh)]

theorem exists_ordered_chart {p k A d : ℝ} (hp : 0 < p) (hd : 0 ≤ d)
    (hdroot : d*(3 : ℝ)^(1/p) ≤ 1)
    (X : Fin 3 → Fin 3 → ℝ) (hX : RawFrame p k A X) :
    ∃ orders signs, OrderedChart p k A d X orders signs := by
  classical
  have hsort (i : Fin 3) : ∃ o : Fin 3 → Fin 3, Function.Bijective o ∧
      |pair X i (o 2)| ≤ |pair X i (o 1)| ∧ |pair X i (o 1)| ≤ |pair X i (o 0)| := by
    obtain ⟨j,k,l,hjk,hjl,hkl,hlo,hhi⟩ := exists_ordered_indices (fun h => |pair X i h|)
    let o : Fin 3 → Fin 3 := ![j,l,k]
    have hinj : Function.Injective o := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [o,Ne.symm hjk,Ne.symm hjl,Ne.symm hkl]
    exact ⟨o,hinj.bijective_of_finite,hlo,hhi⟩
  choose orders hperm hsmall hbig using hsort
  let signs : Fin 3 → Fin 3 → Bool := fun i h => decide (0 ≤ pair X i h)
  refine ⟨orders,signs,hX,hperm,?_,?_⟩
  · intro i
    have hmax (h : Fin 3) : |pair X i h| ≤ |pair X i (orders i 0)| := by
      obtain ⟨j,rfl⟩ := (hperm i).2 h
      fin_cases j
      · exact le_rfl
      · exact hbig i
      · exact (hsmall i).trans (hbig i)
    have hn := HlawkaSchatten.DiagonalCutoff8.norm_le_three_root_max hp (pair X i) (orders i 0) hmax
    have h1 := mul_le_mul_of_nonneg_left hn hd
    have h2 := mul_le_mul_of_nonneg_right hdroot (abs_nonneg (pair X i (orders i 0)))
    change d*lpNorm p (pair X i) ≤ signedPair X (fun i h => decide (0 ≤ pair X i h)) i (orders i 0)
    rw [signedPair_choose]
    nlinarith only [h1,h2]
  · intro i
    simp only [signs,signedPair_choose]
    exact ⟨abs_nonneg _,hsmall i,hbig i⟩

def transform (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (X : Fin 3 → Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ :=
  fun j h => signValue (s h)*X (r j) (c h)

theorem total_transform (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (X : Fin 3 → Fin 3 → ℝ) :
    total (transform r c s X) = fun h => signValue (s h)*total X (c h) := by
  ext h
  simp only [total,Finset.sum_apply,transform,← Finset.mul_sum]
  rw [Equiv.sum_comp r (fun j => X j (c h))]

theorem pair_transform (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (X : Fin 3 → Fin 3 → ℝ) (i : Fin 3) :
    pair (transform r c s X) i = fun h => signValue (s h)*pair X (r i) (c h) := by
  ext h
  simp only [pair,Pi.sub_apply,total_transform,transform]
  ring

theorem norm_transform (p : ℝ) (c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (x : Fin 3 → ℝ) :
    lpNorm p (fun h => signValue (s h)*x (c h)) = lpNorm p x := by
  calc
    _ = lpNorm p (x ∘ c) := by simp [lpNorm, Real.norm_eq_abs, abs_mul, abs_signValue]
    _ = _ := lpNorm_comp_equiv p x c

theorem rawFrame_transform {p k A : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    (hX : RawFrame p k A X) (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) :
    RawFrame p k A (transform r c s X) := by
  have hr (j : Fin 3) : lpNorm p (transform r c s X j)=lpNorm p (X (r j)) := norm_transform p c s _
  have ht : lpNorm p (total (transform r c s X))=lpNorm p (total X) := by
    rw [total_transform,norm_transform]
  have hp (i : Fin 3) : lpNorm p (pair (transform r c s X) i)=lpNorm p (pair X (r i)) := by
    rw [pair_transform,norm_transform]
  constructor
  · simp_rw [hr]
    rw [Equiv.sum_comp r (fun j => lpNorm p (X j))]
    exact hX.sum
  · intro j; rw [hr,ht]; exact hX.row_total (r j)
  · rw [ht]; exact hX.total_one
  · rw [ht]; exact hX.total_cap
  · simp_rw [ht,hp]
    rw [Equiv.sum_comp r (fun j => lpNorm p (pair X j))]
    exact hX.linear_failure

theorem signValue_beq_mul (a b : Bool) : signValue (a==b)*signValue b=signValue a := by
  cases a <;> cases b <;> norm_num [signValue]

theorem signedPair_transform (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (X : Fin 3 → Fin 3 → ℝ) (signs : Fin 3 → Fin 3 → Bool) (i h : Fin 3) :
    signedPair (transform r c s X) (fun i h => signs (r i) (c h)==s h) i h =
      signedPair X signs (r i) (c h) := by
  simp only [signedPair,pair_transform]
  rw [← mul_assoc,signValue_beq_mul]

theorem orderedChart_transform {p k A d : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    {orders : Fin 3 → Fin 3 → Fin 3} {signs : Fin 3 → Fin 3 → Bool}
    (hX : OrderedChart p k A d X orders signs)
    (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) :
    OrderedChart p k A d (transform r c s X)
      (fun i h => c.symm (orders (r i) h)) (fun i h => signs (r i) (c h)==s h) := by
  constructor
  · exact rawFrame_transform hX.raw r c s
  · intro i; exact c.symm.bijective.comp (hX.permutation (r i))
  · intro i
    rw [signedPair_transform,c.apply_symm_apply,pair_transform,norm_transform]
    exact hX.main (r i)
  · intro i
    simp only [signedPair_transform,c.apply_symm_apply]
    exact hX.ordered (r i)


def permutation3 : Fin 6 → Equiv.Perm (Fin 3) := ![
  Equiv.refl _, Equiv.swap 1 2, Equiv.swap 0 1,
  (Equiv.swap 1 2).trans (Equiv.swap 0 1),
  (Equiv.swap 0 1).trans (Equiv.swap 1 2), Equiv.swap 0 2]

theorem permutation_main_0 (o : Fin 3 → Fin 3) (ho : Function.Bijective o)
    (h0 : o 0=0) : o=![0,1,2] ∨ o=![0,2,1] := by
  revert o
  decide

theorem permutation_main_1 (o : Fin 3 → Fin 3) (ho : Function.Bijective o)
    (h0 : o 0=1) : o=![1,0,2] ∨ o=![1,2,0] := by
  revert o
  decide

theorem permutation_main_2 (o : Fin 3 → Fin 3) (ho : Function.Bijective o)
    (h0 : o 0=2) : o=![2,0,1] ∨ o=![2,1,0] := by
  revert o
  decide

theorem normalize_repeated_main (d : Fin 3 → Fin 3) (hd : ¬ Function.Injective d) :
    ∃ ri ci : Fin 6,
      (permutation3 ci).symm (d (permutation3 ri 0)) = 0 ∧
      (permutation3 ci).symm (d (permutation3 ri 1)) = 0 ∧
      ((permutation3 ci).symm (d (permutation3 ri 2)) = 0 ∨
        (permutation3 ci).symm (d (permutation3 ri 2)) = 1) := by
  revert d
  decide


end HlawkaSchatten.DiagonalCutoff4
namespace HlawkaSchatten.DiagonalCutoff4
theorem chart_maximal {p k A d : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    {orders : Fin 3 → Fin 3 → Fin 3} {signs : Fin 3 → Fin 3 → Bool}
    (hX : OrderedChart p k A d X orders signs) (i h : Fin 3) :
    |pair X i h| ≤ signedPair X signs i (orders i 0) := by
  obtain ⟨j,rfl⟩ := (hX.permutation i).2 h
  obtain ⟨h0,h1,h2⟩ := hX.ordered i
  rw [← abs_signedPair X signs i (orders i j)]
  fin_cases j
  · change |signedPair X signs i (orders i 0)| ≤ signedPair X signs i (orders i 0)
    rw [abs_of_nonneg ((h0.trans h1).trans h2)]
  · change |signedPair X signs i (orders i 1)| ≤ signedPair X signs i (orders i 0)
    rw [abs_of_nonneg (h0.trans h1)]
    exact h2
  · change |signedPair X signs i (orders i 2)| ≤ signedPair X signs i (orders i 0)
    rw [abs_of_nonneg h0]
    exact h1.trans h2
end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4

theorem positive_chart_nonnegative {p k A d : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    {orders : Fin 3 → Fin 3 → Fin 3}
    (hX : OrderedChart p k A d X orders (fun _ _ => true)) :
    ∀ i h, 0 ≤ pair X i h := by
  intro i h
  obtain ⟨j,rfl⟩ := (hX.permutation i).2 h
  have hh := hX.ordered i
  simp only [signedPair,signValue,Bool.true_eq,if_true,one_mul] at hh
  fin_cases j
  · exact (hh.1.trans hh.2.1).trans hh.2.2
  · exact hh.1.trans hh.2.1
  · exact hh.1

theorem positive_chart_tailratio {p k A d rho : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    {orders : Fin 3 → Fin 3 → Fin 3}
    (hX : OrderedChart p k A d X orders (fun _ _ => true))
    (hm : ∀ i, orders i 0=i)
    (hbig : ∀ i, pair X i (orders i 1) ≤ rho*pair X i i) :
    ∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i := by
  intro i h hih
  rw [abs_of_nonneg (positive_chart_nonnegative hX i h)]
  obtain ⟨j,rfl⟩ := (hX.permutation i).2 h
  have hh := hX.ordered i
  simp only [signedPair,signValue,Bool.true_eq,if_true,one_mul] at hh
  fin_cases j
  · exact (hih (hm i).symm).elim
  · exact hbig i
  · exact hh.2.1.trans (hbig i)

theorem positive_chart_frame {p k k' A d : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    {orders : Fin 3 → Fin 3 → Fin 3}
    (hX : OrderedChart p k A d X orders (fun _ _ => true))
    (hfine : RawFrame p k' A X) (hm : ∀ i, orders i 0=i) :
    Frame p k' A d X := by
  refine ⟨hfine.sum,hfine.row_total,hfine.total_one,hfine.total_cap,?_,?_,hfine.linear_failure⟩
  · intro i
    simpa only [signedPair,signValue,Bool.true_eq,if_true,one_mul,hm] using hX.main i
  · intro i h
    simpa only [signedPair,signValue,Bool.true_eq,if_true,one_mul,hm] using chart_maximal hX i h

theorem positive_tailratio_transform_back {rho : ℝ} (r : Equiv.Perm (Fin 3))
    (X : Fin 3 → Fin 3 → ℝ)
    (hh : ∀ i h, i ≠ h → |pair (transform r r (fun _ => true) X) i h| ≤
      rho*pair (transform r r (fun _ => true) X) i i) :
    ∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i := by
  intro i h hih
  have hne : r.symm i ≠ r.symm h := fun he => hih (r.symm.injective he)
  have hh := hh (r.symm i) (r.symm h) hne
  simpa only [pair_transform,signValue,Bool.true_eq,if_true,one_mul,r.apply_symm_apply] using hh

theorem rawFrame_weaken_k {p k k' A : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    (hp : 1 ≤ p) (hX : RawFrame p k A X) (hk : k' ≤ k) : RawFrame p k' A X := by
  have f := raw_linear_data hp X hX
  have hs : (∑ i, lpNorm p (pair X i)) ≤ 6 := by
    rw [Fin.sum_univ_three]
    have hh := f.sum
    linarith only [f.Ptriangle 0,f.Ptriangle 1,f.Ptriangle 2,hh]
  refine ⟨hX.sum,hX.row_total,hX.total_one,hX.total_cap,?_⟩
  have hh := mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hs)
  linarith only [hh,hX.linear_failure]

end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
open HlawkaSchatten.DiagonalFailureBundle HlawkaSchatten.DiagonalRealBundle
namespace HlawkaSchatten.DiagonalCutoff4

theorem first_main_root {p : ℝ} (hp : 4 ≤ p) :
    (37991/50000:ℝ)*(3:ℝ)^(1/p) ≤ 1 := by
  have hcap : (3:ℝ)^(1/4:ℝ) ≤ (50000/37991:ℝ) := by
    have h := rpow_le_of_pow_le (x := (3:ℝ)) (X := (50000/37991:ℝ))
      (by norm_num) (by norm_num) 1 4 (by norm_num) (by norm_num)
    simpa using h
  have hmono := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<4) hp)
  nlinarith only [hcap,hmono]

end HlawkaSchatten.DiagonalCutoff4


namespace HlawkaSchatten.DiagonalCutoff12
theorem norm_cap_of_power_budget {p a U : ℝ} (hp : 0 < p) (ha : 0 ≤ a)
    (hap : a ≤ p) (hU : 0 ≤ U) (b x : Fin 3 → ℝ)
    (hb0 : ∀ i, 0 ≤ b i) (hb1 : ∀ i, b i ≤ 1)
    (hx : ∀ i, |x i| ≤ U*b i) (hbudget : (∑ i, (b i)^a) ≤ 1) :
    lpNorm p x ≤ U := by
  have hs : (∑ i, (b i)^p) ≤ 1 :=
    (Finset.sum_le_sum fun i _ => Real.rpow_le_rpow_of_exponent_ge'
      (hb0 i) (hb1 i) ha hap).trans hbudget
  have hsum : (∑ i, ‖x i‖^p) ≤ U^p := by
    calc
      _ ≤ ∑ i, U^p*(b i)^p := by
        apply Finset.sum_le_sum
        intro i _
        rw [Real.norm_eq_abs, ← Real.mul_rpow hU (hb0 i)]
        exact Real.rpow_le_rpow (abs_nonneg _) (hx i) hp.le
      _ = U^p*(∑ i, (b i)^p) := by rw [Finset.mul_sum]
      _ ≤ U^p*1 := mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg hU p)
      _ = U^p := mul_one _
  have h := Real.rpow_le_rpow
    (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg (x i)) p)
    hsum (one_div_nonneg.mpr hp.le)
  rw [one_div, Real.rpow_rpow_inv hU hp.ne'] at h
  simpa only [lpNorm, one_div] using h
end HlawkaSchatten.DiagonalCutoff12
namespace HlawkaSchatten.DiagonalCutoff6
theorem norm_cap_power_sum {p a C : ℝ} (hp : 0 < p) (ha : 0 ≤ a)
    (hap : a ≤ p) (hC : 0 < C) (x : Fin 3 → ℝ)
    (hx : ∀ i, |x i| ≤ C) (hbudget : (∑ i, |x i|^a) ≤ C^a) :
    lpNorm p x ≤ C := by
  apply HlawkaSchatten.DiagonalCutoff12.norm_cap_of_power_budget hp ha hap hC.le
    (fun i => |x i|/C) x
  · intro i; positivity
  · intro i; exact (div_le_one hC).mpr (hx i)
  · intro i; rw [mul_div_cancel₀ _ hC.ne']
  · simp_rw [Real.div_rpow (abs_nonneg _) hC.le]
    rw [← Finset.sum_div]
    exact (div_le_one (Real.rpow_pos_of_pos hC a)).mpr hbudget
end HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.DiagonalConstruction
theorem cyclicA_pos {p t : ℝ} (ht : 0 ≤ t) : 0 < cyclicA p t := by
  unfold cyclicA
  exact Real.rpow_pos_of_pos (by positivity) _

/-- The cyclic pair-sum norm is nonneg. -/
theorem cyclicB_nonneg (p t : ℝ) : 0 ≤ cyclicB p t := by
  unfold cyclicB
  positivity

/-- Raising `cyclicA` to the `p`-th power recovers `t^p + 2`. -/
theorem cyclicA_rpow {p t : ℝ} (hp : 0 < p) (ht : 0 ≤ t) :
    cyclicA p t ^ p = t ^ p + 2 := by
  rw [cyclicA, ← Real.rpow_mul (by positivity : 0 ≤ t ^ p + 2),
    one_div_mul_cancel hp.ne', Real.rpow_one]

/-- Raising `cyclicB` to the `p`-th power recovers `2|1-t|^p + 2^p`. -/
theorem cyclicB_rpow {p : ℝ} (hp : 0 < p) (t : ℝ) :
    cyclicB p t ^ p = 2 * |1 - t| ^ p + (2 : ℝ) ^ p := by
  rw [cyclicB, ← Real.rpow_mul (by positivity :
    0 ≤ 2 * |1 - t| ^ p + (2 : ℝ) ^ p), one_div_mul_cancel hp.ne', Real.rpow_one]

/-- The denominator of the cyclic ratio is strictly positive for `p > 1`. -/
theorem cyclic_denominator_pos {p t : ℝ} (hp : 1 < p) (ht : 0 ≤ t) :
    0 < 6 * cyclicA p t - 3 * cyclicB p t := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have habs : |1 - t| ^ p ≤ 1 + t ^ p := by
    rcases le_total t 1 with h | h
    · have hpow := Real.rpow_le_rpow (abs_nonneg (1 - t))
        (show |1 - t| ≤ 1 by rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith) hp0.le
      rw [Real.one_rpow] at hpow
      linarith [Real.rpow_nonneg ht p]
    · have hpow := Real.rpow_le_rpow (abs_nonneg (1 - t))
        (show |1 - t| ≤ t by rw [abs_of_nonpos (sub_nonpos.mpr h)]; linarith) hp0.le
      linarith
  have htwo : (2 : ℝ) < (2 : ℝ) ^ p := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hp
  have hlt : cyclicB p t ^ p < (2 * cyclicA p t) ^ p := by
    rw [cyclicB_rpow hp0, Real.mul_rpow (by norm_num) (cyclicA_pos ht).le,
      cyclicA_rpow hp0 ht]
    nlinarith [Real.rpow_nonneg ht p]
  have h := (Real.rpow_lt_rpow_iff (cyclicB_nonneg p t)
    (mul_nonneg (by norm_num) (cyclicA_pos ht).le) hp0).mp hlt
  linarith

/-- `cyclicA p` is continuous in `t`. -/
theorem continuous_cyclicA {p : ℝ} (hp : 0 < p) : Continuous (cyclicA p) := by
  exact ((Real.continuous_rpow_const hp.le).add continuous_const).rpow_const
    (fun _ ↦ Or.inr (one_div_nonneg.mpr hp.le))

/-- `cyclicB p` is continuous in `t`. -/
theorem continuous_cyclicB {p : ℝ} (hp : 0 < p) : Continuous (cyclicB p) := by
  apply Continuous.rpow_const _ (fun _ ↦ Or.inr (one_div_nonneg.mpr hp.le))
  exact (continuous_const.mul
    ((continuous_const.sub continuous_id).abs.rpow_const
      (fun _ ↦ Or.inr hp.le))).add continuous_const

/-- `cyclicRatio p` is continuous on `[0, ∞)`. -/
theorem continuousOn_cyclicRatio {p : ℝ} (hp : 1 < p) :
    ContinuousOn (cyclicRatio p) (Set.Ici 0) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  apply ContinuousOn.div
  · exact ((continuous_const.mul (continuous_cyclicA hp0)).sub
      (continuous_const.mul (continuous_const.sub continuous_id).abs)).continuousOn
  · exact ((continuous_const.mul (continuous_cyclicA hp0)).sub
      (continuous_const.mul (continuous_cyclicB hp0))).continuousOn
  · intro t ht
    exact (cyclic_denominator_pos hp ht).ne'

/-- The cyclic constant is attained at some `t ∈ [1/2, 2]`. -/
theorem cyclic_maximum_attained {p : ℝ} (hp : 1 < p) :
    ∃ t ∈ Set.Icc (1 / 2 : ℝ) 2, cyclicRatio p t = cyclicConstant p := by
  have hc := (continuousOn_cyclicRatio hp).mono
    (show Set.Icc (1 / 2 : ℝ) 2 ⊆ Set.Ici 0 from fun t ht ↦ by
      simp only [Set.mem_Ici]; linarith [ht.1])
  obtain ⟨t, ht, heq⟩ := isCompact_Icc.exists_sSup_image_eq
    (Set.nonempty_Icc.mpr (by norm_num : (1 / 2 : ℝ) ≤ 2)) hc
  exact ⟨t, ht, heq.symm⟩

/-- Every cyclic ratio on `[1/2, 2]` is at most `cyclicConstant p`. -/
theorem cyclicRatio_le_constant {p t : ℝ} (hp : 1 < p)
    (ht : t ∈ Set.Icc (1 / 2 : ℝ) 2) : cyclicRatio p t ≤ cyclicConstant p := by
  have hc := (continuousOn_cyclicRatio hp).mono
    (show Set.Icc (1 / 2 : ℝ) 2 ⊆ Set.Ici 0 from fun s hs ↦ by
      simp only [Set.mem_Ici]; linarith [hs.1])
  exact le_csSup (isCompact_Icc.image_of_continuousOn hc).bddAbove
    (Set.mem_image_of_mem (cyclicRatio p) ht)

/-- At `t = 2`, the cyclic ratio equals 1. -/
theorem cyclicRatio_two (p : ℝ) : cyclicRatio p 2 = 1 := by
  have hA : 0 < cyclicA p 2 := cyclicA_pos (by norm_num)
  have hB : cyclicB p 2 = cyclicA p 2 := by
    norm_num [cyclicA, cyclicB, add_comm]
  rw [cyclicRatio, hB]
  norm_num only [sub_self, abs_zero, mul_zero, sub_zero]
  have hden : 6 * cyclicA p 2 - 3 * cyclicA p 2 = 3 * cyclicA p 2 := by ring
  rw [hden, div_self (by positivity)]

/-- The cyclic constant is at least 1. -/
theorem one_le_cyclicConstant {p : ℝ} (hp : 1 < p) : 1 ≤ cyclicConstant p := by
  rw [← cyclicRatio_two p]
  exact cyclicRatio_le_constant hp (by norm_num)


end HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.DiagonalCutoff4

theorem cyclicA_eq_norm {p t : ℝ} (ht : 0 ≤ t) :
    cyclicA p t = lpNorm p ![t,1,1] := by
  simp only [cyclicA,lpNorm,Fin.sum_univ_three]
  congr 1
  change t^p+2=‖t‖^p+‖(1:ℝ)‖^p+‖(1:ℝ)‖^p
  simp [Real.norm_eq_abs,abs_of_nonneg ht]
  ring

theorem cyclicB_eq_norm (p t : ℝ) :
    cyclicB p t = lpNorm p ![2,1-t,1-t] := by
  simp only [cyclicB,lpNorm,Fin.sum_univ_three]
  congr 1
  change 2*|1-t|^p+2^p=‖(2:ℝ)‖^p+‖1-t‖^p+‖1-t‖^p
  norm_num only [Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
  ring

/-- A witness bound retaining the small positive tails in the pair norm. -/
theorem cyclicConstant_lower_from_bounds {p k t AU CU BL : ℝ}
    (hp : 1 < p) (ht : t ∈ Set.Icc (1/2 : ℝ) 2) (hk : 1/2 ≤ k)
    (hA : cyclicA p t ≤ AU) (hC : (3 : ℝ)^(1/p) ≤ CU) (hB : BL ≤ cyclicB p t)
    (hmargin : (6*k-3)*AU+CU*(2-t) < 3*k*BL) :
    k < cyclicConstant p := by
  have hden := cyclic_denominator_pos hp (show 0 ≤ t by linarith [ht.1])
  have h1 := mul_le_mul_of_nonneg_left hA (show 0 ≤ 6*k-3 by linarith)
  have h2 := mul_le_mul_of_nonneg_right hC (show 0 ≤ 2-t by linarith [ht.2])
  have h3 := mul_le_mul_of_nonneg_left hB (show 0 ≤ 3*k by linarith)
  have hratio : k < cyclicRatio p t := by
    rw [cyclicRatio,abs_of_nonneg (show 0 ≤ 2-t by linarith [ht.2]),lt_div_iff₀ hden]
    nlinarith only [h1,h2,h3,hmargin]
  exact hratio.trans_le (cyclicRatio_le_constant hp ht)

/-- An affine supporting line for the singleton norm and a uniform pair cap
give a one-dimensional interval bound for the cyclic quotient. -/
theorem cyclicRatio_upper_from_affine {p t K alpha beta CL BU : ℝ}
    (hp : 1 < p) (ht : t ∈ Set.Icc (1/2 : ℝ) 2) (hK : 1/2 ≤ K)
    (hA : alpha*t+beta ≤ cyclicA p t) (hC : CL ≤ (3 : ℝ)^(1/p))
    (hB : cyclicB p t ≤ BU)
    (hmargin : 3*K*BU ≤ (6*K-3)*(alpha*t+beta)+CL*(2-t)) :
    cyclicRatio p t ≤ K := by
  have hden := cyclic_denominator_pos hp (show 0 ≤ t by linarith [ht.1])
  have h1 := mul_le_mul_of_nonneg_left hA (show 0 ≤ 6*K-3 by linarith)
  have h2 := mul_le_mul_of_nonneg_right hC (show 0 ≤ 2-t by linarith [ht.2])
  have h3 := mul_le_mul_of_nonneg_left hB (show 0 ≤ 3*K by linarith)
  rw [cyclicRatio,abs_of_nonneg (show 0 ≤ 2-t by linarith [ht.2]),div_le_iff₀ hden]
  nlinarith only [h1,h2,h3,hmargin]

theorem cyclicConstant_upper_of_ratios {p K : ℝ} (hp : 1 < p)
    (h : ∀ t ∈ Set.Icc (1/2 : ℝ) 2, cyclicRatio p t ≤ K) :
    cyclicConstant p ≤ K := by
  obtain ⟨t,ht,he⟩ := cyclic_maximum_attained hp
  rw [← he]
  exact h t ht

theorem cyclicA_cap_from_power {p a t C : ℝ}
    (hp : 0 < p) (ha : 0 ≤ a) (hap : a ≤ p)
    (ht : 0 ≤ t) (htC : t ≤ C) (hC : 1 ≤ C)
    (hbudget : t^a+2 ≤ C^a) : cyclicA p t ≤ C := by
  rw [cyclicA_eq_norm ht]
  apply norm_cap_power_sum hp ha hap (by linarith)
  · intro i; fin_cases i <;> simp [abs_of_nonneg ht] <;> linarith
  · simp [Fin.sum_univ_three,abs_of_nonneg ht]
    nlinarith only [hbudget]

theorem cyclicB_cap_from_power {p a t H C : ℝ}
    (hp : 0 < p) (ha : 0 ≤ a) (hap : a ≤ p)
    (hH : 0 ≤ H) (hHC : H ≤ C) (hC : 2 ≤ C) (ht : |1-t| ≤ H)
    (hbudget : (2 : ℝ)^a+2*H^a ≤ C^a) : cyclicB p t ≤ C := by
  rw [cyclicB_eq_norm]
  apply norm_cap_power_sum hp ha hap (by linarith)
  · intro i; fin_cases i <;> simp <;> linarith
  · have htail := Real.rpow_le_rpow (abs_nonneg (1-t)) ht ha
    simp [Fin.sum_univ_three]
    nlinarith only [htail,hbudget]

end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option exponentiation.threshold 40000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle
namespace HlawkaSchatten.DiagonalCutoff4
theorem lower_support_w1000 (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (8193/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (1249534509/1250000000 : ℝ)*x 0 + (1977147/1000000000 : ℝ)*x 1 + (1977147/1000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8193/2048 : ℝ)) 8193 6145 (by norm_num)
    (by linarith) (by norm_num) hpb (by norm_num) ![(1249534509/1250000000 : ℝ), (1977147/1000000000 : ℝ), (1977147/1000000000 : ℝ)] ![(3998014109121/4000000000000 : ℝ), (24823629971/100000000000000 : ℝ), (24823629971/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem scalar_lower_w1000 (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (8193/2048 : ℝ)) :
    (73355403/50000000 : ℝ) < cyclicConstant p := by
  have htpow : (187215817/250000000 : ℝ) ^ (4 : ℝ) ≤ (628984742767873/2000000000000000 : ℝ) := by
    have h := rpow_le_of_pow_le (x := (187215817/250000000 : ℝ)) (X := (628984742767873/2000000000000000 : ℝ)) (by norm_num) (by norm_num) 4 1 (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num
  have hAU : (4628984742767873/2000000000000000 : ℝ) ≤ (12334283843055903/10000000000000000 : ℝ) ^ (4 : ℝ) := by
    have h := le_rpow_of_pow_le (x := (12334283843055903/10000000000000000 : ℝ)) (X := (4628984742767873/2000000000000000 : ℝ)) (by norm_num) 4 1 (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num
  have hCU : (3 : ℝ) ^ (1/4 : ℝ) ≤ (526429605180997/400000000000000 : ℝ) := by
    have h := rpow_le_of_pow_le (x := (3 : ℝ)) (X := (526429605180997/400000000000000 : ℝ)) (by norm_num) (by norm_num) 1 4 (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num
  have hA : cyclicA p (187215817/250000000 : ℝ) ≤ (12334283843055903/10000000000000000 : ℝ) := by
    apply cyclicA_cap_from_power (a := (4 : ℝ)) (by linarith) (by norm_num) hpa
      (by norm_num) (by norm_num) (by norm_num)
    linarith only [htpow,hAU]
  have hC : (3 : ℝ)^(1/p) ≤ (526429605180997/400000000000000 : ℝ) := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
      (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < (4 : ℝ)) hpa)
    exact h.trans hCU
  have hB : (250031035359065901/125000000000000000 : ℝ) ≤ cyclicB p (187215817/250000000 : ℝ) := by
    have h := lower_support_w1000 p hpa hpb ![2,1-(187215817/250000000 : ℝ),1-(187215817/250000000 : ℝ)]
    change (1249534509/1250000000 : ℝ)*2+(1977147/1000000000 : ℝ)*(1-(187215817/250000000 : ℝ))+(1977147/1000000000 : ℝ)*(1-(187215817/250000000 : ℝ)) ≤ lpNorm p ![2,1-(187215817/250000000 : ℝ),1-(187215817/250000000 : ℝ)] at h
    rw [cyclicB_eq_norm]
    norm_num at h ⊢
    linarith only [h]
  exact cyclicConstant_lower_from_bounds (by linarith) (by norm_num) (by norm_num)
    hA hC hB (by norm_num)
theorem upper_support_w1000_0 (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (8193/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (1096691579/5000000000 : ℝ)*x 0 + (2672809437/5000000000 : ℝ)*x 1 + (2672809437/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8193/2048 : ℝ)) 8193 6145 (by norm_num)
    (by linarith) (by norm_num) hpb (by norm_num) ![(1096691579/5000000000 : ℝ), (2672809437/5000000000 : ℝ), (2672809437/5000000000 : ℝ)] ![(82680246779/625000000000 : ℝ), (10846395063237/25000000000000 : ℝ), (10846395063237/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem ratio_upper_w1000_0 (p t : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (8193/2048 : ℝ))
    (htlo : (1/2 : ℝ) ≤ t) (hthi : t ≤ (1 : ℝ)) : cyclicRatio p t ≤ (3/2 : ℝ) := by
  have hCL : (658014947541/500000000000 : ℝ) ≤ (3 : ℝ) ^ (2048/8193 : ℝ) := by
    have h := le_rpow_of_pow_le (x := (3 : ℝ)) (X := (658014947541/500000000000 : ℝ)) (by norm_num) 2048 8193 (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num
  have hHpow : (1/2 : ℝ) ^ (4 : ℝ) ≤ (1/16 : ℝ) := by
    have h := rpow_le_of_pow_le (x := (1/2 : ℝ)) (X := (1/16 : ℝ)) (by norm_num) (by norm_num) 4 1 (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num
  have hTwopow : (2 : ℝ) ^ (4 : ℝ) ≤ (16 : ℝ) := by
    have h := rpow_le_of_pow_le (x := (2 : ℝ)) (X := (16 : ℝ)) (by norm_num) (by norm_num) 4 1 (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num
  have hBU : (129/8 : ℝ) ≤ (20038948577837743/10000000000000000 : ℝ) ^ (4 : ℝ) := by
    have h := le_rpow_of_pow_le (x := (20038948577837743/10000000000000000 : ℝ)) (X := (129/8 : ℝ)) (by norm_num) 4 1 (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num
  have hA : (1096691579/5000000000 : ℝ)*t+(2672809437/2500000000 : ℝ) ≤ cyclicA p t := by
    have h := upper_support_w1000_0 p hpa hpb ![t,1,1]
    change (1096691579/5000000000 : ℝ)*t+(2672809437/5000000000 : ℝ)*1+(2672809437/5000000000 : ℝ)*1 ≤ lpNorm p ![t,1,1] at h
    rw [cyclicA_eq_norm (by linarith : 0 ≤ t)]
    norm_num at h ⊢
    linarith only [h]
  have hC : (658014947541/500000000000 : ℝ) ≤ (3 : ℝ)^(1/p) := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
      (one_div_le_one_div_of_le (by linarith : (0 : ℝ) < p) hpb)
    exact hCL.trans (by norm_num at h ⊢; exact h)
  have hB : cyclicB p t ≤ (20038948577837743/10000000000000000 : ℝ) := by
    apply cyclicB_cap_from_power (a := (4 : ℝ)) (H := (1/2 : ℝ))
      (by linarith) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num)
    · exact abs_le.mpr ⟨by linarith,by linarith⟩
    · linarith only [hHpow,hTwopow,hBU]
  apply cyclicRatio_upper_from_affine (by linarith) ⟨by linarith,by linarith⟩ (by norm_num) hA hC hB
  norm_num
  linarith only [htlo,hthi]
theorem upper_support_w1000_1 (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (8193/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (1096691579/2500000000 : ℝ)*x 0 + (1096691579/2500000000 : ℝ)*x 1 + (1096691579/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8193/2048 : ℝ)) 8193 6145 (by norm_num)
    (by linarith) (by norm_num) hpb (by norm_num) ![(1096691579/2500000000 : ℝ), (1096691579/2500000000 : ℝ), (1096691579/2500000000 : ℝ)] ![(1041666666369/3125000000000 : ℝ), (1041666666369/3125000000000 : ℝ), (1041666666369/3125000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem ratio_upper_w1000_1 (p t : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (8193/2048 : ℝ))
    (htlo : (1 : ℝ) ≤ t) (hthi : t ≤ (3/2 : ℝ)) : cyclicRatio p t ≤ (3/2 : ℝ) := by
  have hCL : (658014947541/500000000000 : ℝ) ≤ (3 : ℝ) ^ (2048/8193 : ℝ) := by
    have h := le_rpow_of_pow_le (x := (3 : ℝ)) (X := (658014947541/500000000000 : ℝ)) (by norm_num) 2048 8193 (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num
  have hHpow : (1/2 : ℝ) ^ (4 : ℝ) ≤ (1/16 : ℝ) := by
    have h := rpow_le_of_pow_le (x := (1/2 : ℝ)) (X := (1/16 : ℝ)) (by norm_num) (by norm_num) 4 1 (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num
  have hTwopow : (2 : ℝ) ^ (4 : ℝ) ≤ (16 : ℝ) := by
    have h := rpow_le_of_pow_le (x := (2 : ℝ)) (X := (16 : ℝ)) (by norm_num) (by norm_num) 4 1 (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num
  have hBU : (129/8 : ℝ) ≤ (20038948577837743/10000000000000000 : ℝ) ^ (4 : ℝ) := by
    have h := le_rpow_of_pow_le (x := (20038948577837743/10000000000000000 : ℝ)) (X := (129/8 : ℝ)) (by norm_num) 4 1 (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num
  have hA : (1096691579/2500000000 : ℝ)*t+(1096691579/1250000000 : ℝ) ≤ cyclicA p t := by
    have h := upper_support_w1000_1 p hpa hpb ![t,1,1]
    change (1096691579/2500000000 : ℝ)*t+(1096691579/2500000000 : ℝ)*1+(1096691579/2500000000 : ℝ)*1 ≤ lpNorm p ![t,1,1] at h
    rw [cyclicA_eq_norm (by linarith : 0 ≤ t)]
    norm_num at h ⊢
    linarith only [h]
  have hC : (658014947541/500000000000 : ℝ) ≤ (3 : ℝ)^(1/p) := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
      (one_div_le_one_div_of_le (by linarith : (0 : ℝ) < p) hpb)
    exact hCL.trans (by norm_num at h ⊢; exact h)
  have hB : cyclicB p t ≤ (20038948577837743/10000000000000000 : ℝ) := by
    apply cyclicB_cap_from_power (a := (4 : ℝ)) (H := (1/2 : ℝ))
      (by linarith) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num)
    · exact abs_le.mpr ⟨by linarith,by linarith⟩
    · linarith only [hHpow,hTwopow,hBU]
  apply cyclicRatio_upper_from_affine (by linarith) ⟨by linarith,by linarith⟩ (by norm_num) hA hC hB
  norm_num
  linarith only [htlo,hthi]
theorem upper_support_w1000_2 (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (8193/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (7790561863/10000000000 : ℝ)*x 0 + (576964417/2500000000 : ℝ)*x 1 + (576964417/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8193/2048 : ℝ)) 8193 6145 (by norm_num)
    (by linarith) (by norm_num) hpb (by norm_num) ![(7790561863/10000000000 : ℝ), (576964417/2500000000 : ℝ), (576964417/2500000000 : ℝ)] ![(71685434601031/100000000000000 : ℝ), (1415728268957/10000000000000 : ℝ), (1415728268957/10000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem ratio_upper_w1000_2 (p t : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (8193/2048 : ℝ))
    (htlo : (3/2 : ℝ) ≤ t) (hthi : t ≤ (2 : ℝ)) : cyclicRatio p t ≤ (3/2 : ℝ) := by
  have hCL : (658014947541/500000000000 : ℝ) ≤ (3 : ℝ) ^ (2048/8193 : ℝ) := by
    have h := le_rpow_of_pow_le (x := (3 : ℝ)) (X := (658014947541/500000000000 : ℝ)) (by norm_num) 2048 8193 (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num
  have hHpow : (1 : ℝ) ^ (4 : ℝ) ≤ (1 : ℝ) := by
    have h := rpow_le_of_pow_le (x := (1 : ℝ)) (X := (1 : ℝ)) (by norm_num) (by norm_num) 4 1 (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num
  have hTwopow : (2 : ℝ) ^ (4 : ℝ) ≤ (16 : ℝ) := by
    have h := rpow_le_of_pow_le (x := (2 : ℝ)) (X := (16 : ℝ)) (by norm_num) (by norm_num) 4 1 (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num
  have hBU : (18 : ℝ) ≤ (10298835719535589/5000000000000000 : ℝ) ^ (4 : ℝ) := by
    have h := le_rpow_of_pow_le (x := (10298835719535589/5000000000000000 : ℝ)) (X := (18 : ℝ)) (by norm_num) 4 1 (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num
  have hA : (7790561863/10000000000 : ℝ)*t+(576964417/1250000000 : ℝ) ≤ cyclicA p t := by
    have h := upper_support_w1000_2 p hpa hpb ![t,1,1]
    change (7790561863/10000000000 : ℝ)*t+(576964417/2500000000 : ℝ)*1+(576964417/2500000000 : ℝ)*1 ≤ lpNorm p ![t,1,1] at h
    rw [cyclicA_eq_norm (by linarith : 0 ≤ t)]
    norm_num at h ⊢
    linarith only [h]
  have hC : (658014947541/500000000000 : ℝ) ≤ (3 : ℝ)^(1/p) := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
      (one_div_le_one_div_of_le (by linarith : (0 : ℝ) < p) hpb)
    exact hCL.trans (by norm_num at h ⊢; exact h)
  have hB : cyclicB p t ≤ (10298835719535589/5000000000000000 : ℝ) := by
    apply cyclicB_cap_from_power (a := (4 : ℝ)) (H := (1 : ℝ))
      (by linarith) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num)
    · exact abs_le.mpr ⟨by linarith,by linarith⟩
    · linarith only [hHpow,hTwopow,hBU]
  apply cyclicRatio_upper_from_affine (by linarith) ⟨by linarith,by linarith⟩ (by norm_num) hA hC hB
  norm_num
  linarith only [htlo,hthi]
theorem scalar_upper_w1000 (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (8193/2048 : ℝ)) : cyclicConstant p ≤ (3/2 : ℝ) := by
  apply cyclicConstant_upper_of_ratios (by linarith)
  intro t ht
  by_cases ht1 : t ≤ 1
  · exact ratio_upper_w1000_0 p t hpa hpb ht.1 ht1
  by_cases ht2 : t ≤ 3/2
  · exact ratio_upper_w1000_1 p t hpa hpb (by linarith) ht2
  exact ratio_upper_w1000_2 p t hpa hpb (by linarith) ht.2
end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators
namespace HlawkaSchatten.DiagonalCutoff6

theorem rows_norm_cap_real {p a ell u v w U : ℝ}
    (hp : 0 < p) (ha : 0 ≤ a) (hap : a ≤ p)
    (hell : 0 ≤ ell) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hU : 0 < U) (huU : u ≤ U) (hwU : w ≤ U)
    (hbudget : (u/U)^a+2*(w/U)^a ≤ 1)
    (X : Fin 3 → Fin 3 → ℝ)
    (hbox : ∀ j i, if j=i then -u ≤ X j i ∧ X j i ≤ -ell
      else v ≤ X j i ∧ X j i ≤ w) : ∀ j, lpNorm p (X j) ≤ U := by
  intro j
  apply HlawkaSchatten.DiagonalCutoff12.norm_cap_of_power_budget hp ha hap hU.le
    (fun i => if j=i then u/U else w/U) (X j)
  · intro i;split_ifs <;> positivity
  · intro i;split_ifs
    · exact (div_le_one hU).mpr huU
    · exact (div_le_one hU).mpr hwU
  · intro i
    have hb := hbox j i
    by_cases hji : j=i
    · simp only [if_pos hji] at hb ⊢
      rw [mul_div_cancel₀ _ hU.ne']
      exact abs_le.mpr ⟨hb.1,by linarith [hb.2]⟩
    · simp only [if_neg hji] at hb ⊢
      rw [mul_div_cancel₀ _ hU.ne']
      exact abs_le.mpr ⟨by linarith [hb.1],hb.2⟩
  · fin_cases j <;> norm_num [Fin.sum_univ_three,Fin.ext_iff] <;> nlinarith only [hbudget]

end HlawkaSchatten.DiagonalCutoff6
set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4

theorem positive_box_w1000 (p A d : ℝ) (hA : A ≤ 3)
    (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (8193/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (73355403/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2/5 : ℝ)*pair X i i) :
    ∀ j i, if j = i then -(62223/100000 : ℝ) ≤ X j i ∧ X j i ≤ -(7399/12500 : ℝ)
      else (39681/50000 : ℝ) ≤ X j i ∧ X j i ≤ (207/250 : ℝ) := by
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have h0 := rectangle_w1000_s0 p A d hA hpa hpb X hX hsign
    hratio (by simpa using hsign)
  have h1 := rectangle_w1000_s1 p A d hA hpa hpb X hX hsign
    (by intro i j hij; have hh := (h0 i j hij).2; nlinarith only [hh,hmain i])
    (by intro i j hij; have hh := (h0 i j hij).1; nlinarith only [hh,hmain i])
  have h2 := rectangle_w1000_s2 p A d hA hpa hpb X hX hsign
    (by intro i j hij; have hh := (h1 i j hij).2; nlinarith only [hh,hmain i])
    (by intro i j hij; have hh := (h1 i j hij).1; nlinarith only [hh,hmain i])
  have h3 := rectangle_w1000_s3 p A d hA hpa hpb X hX hsign
    (by intro i j hij; have hh := (h2 i j hij).2; nlinarith only [hh,hmain i])
    (by intro i j hij; have hh := (h2 i j hij).1; nlinarith only [hh,hmain i])
  have h4 := rectangle_w1000_s4 p A d hA hpa hpb X hX hsign
    (by intro i j hij; have hh := (h3 i j hij).2; nlinarith only [hh,hmain i])
    (by intro i j hij; have hh := (h3 i j hij).1; nlinarith only [hh,hmain i])
  have h5 := rectangle_w1000_s5 p A d hA hpa hpb X hX hsign
    (by intro i j hij; have hh := (h4 i j hij).2; nlinarith only [hh,hmain i])
    (by intro i j hij; have hh := (h4 i j hij).1; nlinarith only [hh,hmain i])
  have h6 := rectangle_w1000_s6 p A d hA hpa hpb X hX hsign
    (by intro i j hij; have hh := (h5 i j hij).2; nlinarith only [hh,hmain i])
    (by intro i j hij; have hh := (h5 i j hij).1; nlinarith only [hh,hmain i])
  have h7 := rectangle_w1000_s7 p A d hA hpa hpb X hX hsign
    (by intro i j hij; have hh := (h6 i j hij).2; nlinarith only [hh,hmain i])
    (by intro i j hij; have hh := (h6 i j hij).1; nlinarith only [hh,hmain i])
  have h8 := rectangle_w1000_s8 p A d hA hpa hpb X hX hsign
    (by intro i j hij; have hh := (h7 i j hij).2; nlinarith only [hh,hmain i])
    (by intro i j hij; have hh := (h7 i j hij).1; nlinarith only [hh,hmain i])
  have h9 := rectangle_w1000_s9 p A d hA hpa hpb X hX hsign
    (by intro i j hij; have hh := (h8 i j hij).2; nlinarith only [hh,hmain i])
    (by intro i j hij; have hh := (h8 i j hij).1; nlinarith only [hh,hmain i])
  have h10 := rectangle_w1000_box p A d hA hpa hpb X hX hsign
    (by intro i j hij; have hh := (h9 i j hij).2; nlinarith only [hh,hmain i])
    (by intro i j hij; have hh := (h9 i j hij).1; nlinarith only [hh,hmain i])

  exact h10

end HlawkaSchatten.DiagonalCutoff4


open Set Filter
open scoped Topology BigOperators
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
open HlawkaSchatten.DiagonalFailureBundle HlawkaSchatten.DiagonalRealBundle

namespace HlawkaSchatten.DiagonalCutoff4

noncomputable section

private abbrev Matrix3 := Fin 3 → Fin 3 → ℝ
private abbrev frameK : ℝ := 73355403/50000000
private abbrev frameQ : ℝ := 12389/20000
private abbrev frameA : ℝ := 37167/20000
private abbrev nearMin : ℝ := 79/20
private abbrev ell : ℝ := 2959/5000
private abbrev u : ℝ := 389/625
private abbrev v : ℝ := 1587/2000
private abbrev w : ℝ := 4141/5000

private def enlargedBox (X : Matrix3) : Prop :=
  ∀ j i, if j=i then -u < X j i ∧ X j i < -ell else v < X j i ∧ X j i < w

private def orientedBox (X : Matrix3) : Prop :=
  ∃ c : Equiv.Perm (Fin 3), ∃ signs : Fin 3 → Bool,
    enlargedBox (transform (Equiv.refl (Fin 3)) c signs X)

private theorem rawFrame_four_oriented (X : Matrix3) (hr : RawFrame 4 frameK frameA X) :
    orientedBox X := by
  have hc := rawFrame_weaken_k (by norm_num : (1:ℝ) ≤ 4) hr
    (by norm_num [frameK] : (3667/2500:ℝ) ≤ frameK)
  obtain ⟨orders, signs, hchart⟩ := exists_ordered_chart (by norm_num : (0:ℝ) < 4)
    (by norm_num : (0:ℝ) ≤ 37991/50000) (first_main_root (le_refl 4)) X hc
  have hinj := ordered_main_injective 4 (le_refl 4) (by norm_num) X orders signs hchart
  let c : Equiv.Perm (Fin 3) := Equiv.ofBijective (fun i => orders i 0) hinj.bijective_of_finite
  let s : Fin 3 → Bool := fun h => signs 0 (c h)
  let Y := transform (Equiv.refl (Fin 3)) c s X
  have hh := orderedChart_transform hchart (Equiv.refl (Fin 3)) c s
  have hm (i : Fin 3) : c.symm (orders i 0) = i := c.symm_apply_apply i
  have hfirst (h : Fin 3) : (signs 0 (c h) == s h) = true := by simp [s]
  have hs := distinct_chart_positive 4 (le_refl 4) (by norm_num) Y _ _ hh hfirst hm
  rw [hs] at hh
  have hframe := positive_chart_frame hh (rawFrame_transform hr (Equiv.refl (Fin 3)) c s) hm
  have hratio := positive_chart_ratio 4 (le_refl 4) (by norm_num) Y _ hh hm
  have hb := positive_box_w1000 4 frameA (37991/50000) (by norm_num [frameA])
    (le_refl 4) (by norm_num) Y hframe (fun i h _ => positive_chart_nonnegative hh i h) hratio
  refine ⟨c, s, fun j i => ?_⟩
  have hij := hb j i
  change if j=i then -u < Y j i ∧ Y j i < -ell else v < Y j i ∧ Y j i < w
  split_ifs at hij ⊢ <;> constructor <;> norm_num [u,ell,v,w] <;> linarith only [hij.1,hij.2]

private theorem enlargedBox_nonnegative {p : ℝ} (hp : nearMin ≤ p)
    (hKlo : frameK < cyclicConstant p) (hKhi : cyclicConstant p ≤ 151/100)
    (X : Matrix3) (hX : enlargedBox X) : 0 ≤ tripleDeficit p (cyclicConstant p) X := by
  change (79/20:ℝ) ≤ p at hp
  change (73355403/50000000:ℝ) < cyclicConstant p at hKlo
  have hbox : ∀ j i, if j=i then -u ≤ X j i ∧ X j i ≤ -ell else v ≤ X j i ∧ X j i ≤ w := by
    intro j i
    have h := hX j i
    split_ifs at h ⊢ <;> exact ⟨h.1.le,h.2.le⟩
  have hpow (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x^79 ≤ y^20) : x^nearMin ≤ y := by
    exact rpow_le_of_pow_le hx hy 79 20 (by norm_num) h
  have hdiag := hpow (1556/2575) (137/1000) (by norm_num) (by norm_num) (by norm_num)
  have hoffdiag := hpow (4141/5150) (423/1000) (by norm_num) (by norm_num) (by norm_num)
  have htotpow := hpow (5323/7050) (33/100) (by norm_num) (by norm_num) (by norm_num)
  have hrows := rows_norm_cap_real (a := nearMin) (U := (103/100:ℝ))
    (by linarith only [hp]) (by norm_num [nearMin]) hp
    (by norm_num [ell] : 0 ≤ ell) (by norm_num [u] : 0 ≤ u)
    (by norm_num [v] : 0 ≤ v) (by norm_num [w] : 0 ≤ w)
    (by norm_num) (by norm_num [u]) (by norm_num [w])
    (show (u/(103/100))^nearMin+2*(w/(103/100))^nearMin ≤ 1 by
      norm_num [u,w] at hdiag hoffdiag ⊢
      linarith only [hdiag,hoffdiag]) X hbox
  have coord (i : Fin 3) : |(X 0+X 1+X 2) i| ≤ (5323/5000:ℝ) := by
    have h0 := hbox 0 i
    have h1 := hbox 1 i
    have h2 := hbox 2 i
    fin_cases i <;> norm_num [Fin.ext_iff, u, ell, v, w] at h0 h1 h2 ⊢ <;>
      apply abs_le.mpr <;> constructor <;> linarith only [h0.1,h0.2,h1.1,h1.2,h2.1,h2.2]
  have htotal : lpNorm p (X 0+X 1+X 2) ≤ (141/100:ℝ) := by
    apply HlawkaSchatten.DiagonalCutoff12.norm_cap_of_power_budget (by linarith only [hp])
      (a := nearMin) (by norm_num [nearMin]) hp (by norm_num : (0 : ℝ) ≤ 141/100)
      (fun _ : Fin 3 => (5323/7050:ℝ)) (X 0+X 1+X 2)
    · intro i; norm_num
    · intro i; norm_num
    · intro i; norm_num; exact coord i
    · norm_num [Fin.sum_univ_three] at htotpow ⊢ <;> linarith only [htotpow]
  have hpairs : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → 2*v ≤ X j i+X k i := by
    intro i j k hij hik _
    have h1 := hbox j i
    have h2 := hbox k i
    simp only [if_neg hij.symm] at h1
    simp only [if_neg hik.symm] at h2
    linarith only [h1.1,h2.1]
  have hoff : 6*v ≤ X 0 1+X 0 2+X 1 0+X 1 2+X 2 0+X 2 1 := by
    have h01 := hbox 0 1; have h02 := hbox 0 2
    have h10 := hbox 1 0; have h12 := hbox 1 2
    have h20 := hbox 2 0; have h21 := hbox 2 1
    norm_num [Fin.ext_iff] at h01 h02 h10 h12 h20 h21
    change 6*(1587/2000:ℝ) ≤ X 0 1+X 0 2+X 1 0+X 1 2+X 2 0+X 2 1
    linarith only [h01.1,h02.1,h10.1,h12.1,h20.1,h21.1]
  have htail (x y : ℝ) (hx : 0 ≤ x) (hx₁ : x ≤ 1) (hy : 0 ≤ y) (h : x^39 ≤ y^20) :
      x^(p-2) ≤ y := by
    have ha := Real.rpow_le_rpow_of_exponent_ge' hx hx₁
      (by norm_num : (0:ℝ) ≤ 39/20) (by linarith only [hp] : (39/20:ℝ) ≤ p-2)
    exact ha.trans (rpow_le_of_pow_le hx hy 39 20 (by norm_num) h)
  have hrT := htail (555540/2551367) (52/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hrC := htail (405820/1565311) (72/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hNT : (7432276408667356546664/402171062978759765625:ℝ)*(555540/2551367:ℝ)^(p-2) ≤ 1 := by
    linarith only [hrT]
  have hNC : (40684662443970514828718967916117/1610174430652679892080437500000:ℝ)*
      (405820/1565311:ℝ)^(p-2) ≤ 2*(36/25:ℝ)-1 := by
    linarith only [hrC]
  apply nonnegative_of_split_curvature_margins (p := p) (Klo := (36/25:ℝ)) (Khi := (151/100:ℝ))
    (ell := ell) (u := u) (v := v) (w := w) (U := (103/100:ℝ)) (A := (141/100:ℝ))
    (J := 2*v) (W0 := 6*v) (m := ell) (M := w) (r := (11/16:ℝ)) (R := (91/125:ℝ))
    (L := 2*v) (s := (4823/5000:ℝ)) (t := (5323/5000:ℝ)) (eta := (591/2500:ℝ))
    (eps1 := (1433/500:ℝ)) (eps2 := (117/200:ℝ))
    (gT := (2094483981588659024/152049551220703125:ℝ))
    (gC := (2615872336139041652974922389/101460266581769369381250000:ℝ))
    (by linarith only [hp]) (by linarith only [hKlo]) (by linarith only [hKlo]) hKhi
  all_goals first
    | exact hbox
    | exact hrows
    | exact htotal
    | exact hpairs
    | exact hoff
    | (norm_num [ell,u,v,w] at hNT ⊢; exact hNT)
    | (norm_num [ell,u,v,w] at hNC ⊢; exact hNC)
    | norm_num [ell,u,v,w]

end
end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4
noncomputable section

private abbrev explicitCutoff : ℝ := 39999999/10000000
private abbrev normError : ℝ := 1/50000000

private theorem near_four_lp_lower {p : ℝ} (hp : 1 ≤ p) (hp4 : p ≤ 4) (X : Fin 3 → ℝ) :
    lpNorm 4 X ≤ lpNorm p X := by
  by_cases hX : X = 0
  · simp [hX, lpNorm_zero (show 0 < p by linarith), lpNorm_zero (show (0:ℝ) < 4 by norm_num)]
  have hp₀ : 0 < p := by linarith
  have hN := lpNorm_pos hp₀ hX
  apply HlawkaSchatten.DiagonalCutoff12.norm_cap_of_power_budget (a := p)
    (by norm_num) hp₀.le hp4 hN.le (fun i => |X i| / lpNorm p X) X
  · intro i; positivity
  · intro i; apply (div_le_one hN).mpr
    simpa only [Real.norm_eq_abs] using norm_apply_le_lpNorm hp X i
  · intro i; rw [mul_div_cancel₀ _ hN.ne']
  · simp_rw [Real.div_rpow (abs_nonneg _) hN.le, ← Finset.sum_div]
    rw [lpNorm_rpow hp₀]
    simp only [Real.norm_eq_abs]
    have hm : (∑ i : Fin 3, |X i| ^ p) ≠ 0 := by
      rw [← show lpNorm p X ^ p = ∑ i : Fin 3, |X i| ^ p by simpa [Real.norm_eq_abs] using lpNorm_rpow hp₀ X]
      positivity
    rw [div_self hm]

private theorem near_four_lp_factor {p : ℝ} (hp : 0 < p) (hp4 : p ≤ 4) (X : Fin 3 → ℝ) :
    lpNorm p X ≤ (3:ℝ)^(1/p-1/4) * lpNorm 4 X := by
  let a (i : Fin 3) := ‖X i‖ ^ (4:ℝ)
  let A := ∑ i : Fin 3, a i
  have hA : 0 ≤ A := Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (norm_nonneg _) _)
  have hJ := (Real.concaveOn_rpow (p := p/4) (by positivity) (by linarith)).le_map_sum
    (t := (Finset.univ : Finset (Fin 3))) (w := fun _ => (1/3:ℝ)) (p := a)
    (fun _ _ => by norm_num) (by norm_num [Fin.sum_univ_three])
    (fun i _ => Real.rpow_nonneg (norm_nonneg _) _)
  have heq (i : Fin 3) : a i ^ (p/4) = ‖X i‖ ^ p := by
    dsimp [a]
    rw [← Real.rpow_mul (abs_nonneg (X i))]
    congr 1
    ring
  simp_rw [smul_eq_mul, heq, ← Finset.mul_sum] at hJ
  have hJ' : ∑ i : Fin 3, ‖X i‖^p ≤ 3 * ((1/3:ℝ)*A)^(p/4) := by
    change (1/3:ℝ)*(∑ i : Fin 3, ‖X i‖^p) ≤ ((1/3:ℝ)*A)^(p/4) at hJ
    linarith only [hJ]
  unfold lpNorm
  refine (Real.rpow_le_rpow (Finset.sum_nonneg (fun _ _ => by positivity)) hJ' (by positivity)).trans_eq ?_
  change (3 * ((1/3:ℝ)*A)^(p/4))^(1/p) = 3^(1/p-1/4)*A^(1/4)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) (Real.rpow_nonneg (by positivity) _),
    ← Real.rpow_mul (show 0 ≤ (1/3:ℝ)*A by positivity)]
  have hexp : (p/4)*(1/p) = 1/4 := by field_simp
  rw [hexp, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/3) hA, ← mul_assoc,
    show (1/3:ℝ) = 3⁻¹ by norm_num, Real.inv_rpow (by norm_num : (0:ℝ) ≤ 3),
    ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 3),
    ← Real.rpow_add (by norm_num : (0:ℝ) < 3)]
  rfl

private theorem near_four_lp {p : ℝ} (hp : explicitCutoff ≤ p) (hp4 : p ≤ 4) (X : Fin 3 → ℝ) :
    lpNorm 4 X ≤ lpNorm p X ∧ lpNorm p X ≤ (1+normError) * lpNorm 4 X := by
  change (39999999/10000000:ℝ) ≤ p at hp
  have hp0 : 0 < p := by linarith
  refine ⟨near_four_lp_lower (by linarith) hp4 _, (near_four_lp_factor hp0 hp4 _).trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (lpNorm_nonneg _ _)
  let z := 1/p - (1/4:ℝ)
  have hz0 : 0 ≤ z := sub_nonneg.mpr (one_div_le_one_div_of_le hp0 hp4)
  have hz₁ : z ≤ 1/100000000 := by
    have h : 1/p ≤ (1/4+1/100000000:ℝ) := (div_le_iff₀ hp0).mpr (by linarith only [hp])
    dsimp [z]
    linarith only [h]
  have hj := (convexOn_rpow_left (by norm_num : (0:ℝ)<3)).2
    (Set.mem_univ (0:ℝ)) (Set.mem_univ (1:ℝ)) (show 0 ≤ 1-z by linarith only [hz₁]) hz0
    (by ring : 1-z+z=1)
  simp only [smul_eq_mul,mul_zero,mul_one,zero_add,Real.rpow_zero,Real.rpow_one] at hj
  change (3:ℝ)^z ≤ 1+(1/50000000:ℝ)
  exact hj.trans (by linarith only [hz₁])

private theorem near_four_envelope_root {p : ℝ} (hp : 0 < p) (hp4 : p ≤ 4)
    {q : ℝ} (hq : 0 ≤ q) : scalarEnvelopeRoot p q ≤ scalarEnvelopeRoot 4 q := by
  have hj := (Real.concaveOn_rpow (p := p/4) (by positivity) (by linarith)).2
    (show (1:ℝ) ∈ Set.Ici 0 by norm_num)
    (show q^(4:ℝ) ∈ Set.Ici 0 from Real.rpow_nonneg hq _)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ)+1/2=1)
  simp only [smul_eq_mul,mul_one,Real.one_rpow,← Real.rpow_mul hq] at hj
  have he : (4:ℝ)*(p/4)=p := by ring
  rw [he] at hj
  have hj' : (1+q^p)/2 ≤ ((1+q^(4:ℝ))/2)^(p/4) := by
    rw [show (1+q^p)/2 = (1/2:ℝ)+1/2*q^p by ring,
      show (1+q^(4:ℝ))/2 = (1/2:ℝ)+1/2*q^(4:ℝ) by ring]
    exact hj
  unfold scalarEnvelopeRoot
  have hh := Real.rpow_le_rpow (show 0 ≤ (1+q^p)/2 by positivity) hj' (one_div_nonneg.mpr hp.le)
  rw [← Real.rpow_mul (show 0 ≤ (1+q^(4:ℝ))/2 by positivity)] at hh
  have ht : (p/4)*(1/p)=1/4 := by field_simp
  rwa [ht] at hh

private theorem frame_root_bound : scalarEnvelopeRoot 4 frameQ ≤ (21757/25000:ℝ) := by
  have h := rpow_le_of_pow_le (x := (1+frameQ^4)/2) (X := (21757/25000:ℝ))
    (by norm_num [frameQ]) (by norm_num) 1 4 (by norm_num) (by norm_num [frameQ])
  simpa [scalarEnvelopeRoot,Real.rpow_natCast] using h

private theorem near_four_envelope_bound {p : ℝ} (hp : 0 < p) (hp4 : p ≤ 4) :
    scalarEnvelope p frameQ < frameK := by
  have hr := (near_four_envelope_root hp hp4 (by norm_num : 0 ≤ frameQ)).trans frame_root_bound
  have hd : 0 < 2*(1-scalarEnvelopeRoot p frameQ) := by linarith only [hr]
  unfold scalarEnvelope
  apply (div_lt_iff₀ hd).mpr
  change 1-(12389/20000:ℝ) < (73355403/50000000:ℝ)* (2*(1-scalarEnvelopeRoot p frameQ))
  linarith only [hr]

private theorem one_quarter_le_gap {p K : ℝ} (hp : 1 < p) (hp4 : p ≤ 4)
    (hK : frameK ≤ K) (x y z : Fin 3 → ℝ)
    (hS : lpNorm p x + lpNorm p y + lpNorm p z = 1)
    (hf : hlawkaDeficit p K x y z < 0) :
    (1/4:ℝ) ≤ pairGapSum (lpNorm p) x y z := by
  have hK₁ : (1:ℝ) ≤ K := (by norm_num : 1 ≤ frameK).trans hK
  have h0p : 0 < p := by linarith
  have hT := Failure.normalized_failure_total_lt_q hp hK₁ (by norm_num : (0:ℝ) < frameQ)
    (by norm_num) ((near_four_envelope_bound h0p hp4).trans_le hK) x y z hS hf
  have hn := Failure.failure_ne_zero hp.le hK₁ x y z hf
  have hP := normalized_pair_sum_le hp x y z hn.1 hn.2.1 hn.2.2 hS
  have hr : scalarEnvelopeRoot p (lpNorm p (x+y+z)) ≤ scalarEnvelopeRoot p frameQ := by
    unfold scalarEnvelopeRoot
    exact Real.rpow_le_rpow (by
      have h := Real.rpow_nonneg (lpNorm_nonneg p (x+y+z)) p
      linarith only [h]) (by
      have h := Real.rpow_le_rpow (lpNorm_nonneg p _) hT.le h0p.le
      linarith only [h]) (one_div_nonneg.mpr h0p.le)
  have hb := (hr.trans (near_four_envelope_root h0p hp4 (by norm_num : 0 ≤ frameQ))).trans frame_root_bound
  unfold pairGapSum pairGap
  linarith only [hP,hb,hS]

private theorem rpow_three_upper : (3:ℝ)^(1/4:ℝ) ≤ (1316074012953/1000000000000:ℝ) := by
  have h := rpow_le_of_pow_le (x := (3:ℝ)) (X := 1316074012953/1000000000000)
    (by norm_num) (by norm_num) 1 4 (by norm_num) (by norm_num)
  simpa using h

private theorem near_four_cyclic_power {p : ℝ} (hp : explicitCutoff ≤ p) (hp4 : p ≤ 4) :
    (3:ℝ)^(1/4:ℝ) ≤ (3:ℝ)^(1/p) ∧ (3:ℝ)^(1/p) ≤ (1+normError)*(3:ℝ)^(1/4:ℝ) := by
  have h₁ := lpNorm_const (ι := Fin 3) (p := p)
    ((by norm_num : 0 < explicitCutoff).trans_le hp) (1:ℝ)
  have h₄ := lpNorm_const (ι := Fin 3) (p := 4) (by norm_num) (1:ℝ)
  norm_num at h₁ h₄
  simpa only [h₁,h₄,one_div] using near_four_lp hp hp4 (fun _ => 1)

private theorem near_four_cyclic_lower {p : ℝ} (hp : explicitCutoff ≤ p) (hp4 : p ≤ 4) :
    frameK + 1/1000000 < cyclicConstant p := by
  let t : ℝ := 187215817/250000000
  have hp₁ : 1 < p := (by norm_num : 1 < explicitCutoff).trans_le hp
  have ht₀ : 0 ≤ t := by norm_num [t]
  have hA : cyclicA 4 t ≤ (1233428384306/1000000000000:ℝ) := by
    unfold cyclicA
    have h := rpow_le_of_pow_le (x := t^4+2) (X := (1233428384306/1000000000000:ℝ))
      (by norm_num [t]) (by norm_num) 1 4 (by norm_num) (by norm_num [t])
    convert h using 1 <;> norm_num [Real.rpow_natCast]
  have hB : (2000248565019/1000000000000:ℝ) ≤ cyclicB 4 t := by
    unfold cyclicB
    have h := le_rpow_of_pow_le (X := (2000248565019/1000000000000:ℝ)) (x := 2*|1-t|^4+2^4)
      (by norm_num) 1 4 (by norm_num) (by norm_num [t])
    convert h using 1 <;> norm_num [Real.rpow_natCast]
  have ha := (near_four_lp hp hp4 ![t,1,1]).2
  rw [← cyclicA_eq_norm ht₀, ← cyclicA_eq_norm ht₀] at ha
  have hb := (near_four_lp hp hp4 ![2,1-t,1-t]).1
  rw [← cyclicB_eq_norm 4 t, ← cyclicB_eq_norm p t] at hb
  refine cyclicConstant_lower_from_bounds hp₁ (show t ∈ Set.Icc (1/2:ℝ) 2 by norm_num [t])
    (by norm_num) (AU := (1+normError)*(1233428384306/1000000000000:ℝ))
    (CU := (1+normError)*(1316074012953/1000000000000:ℝ))
    (BL := (2000248565019/1000000000000:ℝ)) ?_ ?_ (hB.trans hb) ?_
  · exact ha.trans (mul_le_mul_of_nonneg_left hA (by norm_num))
  · exact (near_four_cyclic_power hp hp4).2.trans (mul_le_mul_of_nonneg_left rpow_three_upper (by norm_num))
  · norm_num [frameK,normError,t]

private theorem near_four_cyclic_upper {p : ℝ} (hp : explicitCutoff ≤ p) (hp4 : p ≤ 4) :
    cyclicConstant p ≤ (151/100:ℝ) := by
  have hp₁ : 1 < p := (by norm_num : 1 < explicitCutoff).trans_le hp
  apply cyclicConstant_upper_of_ratios hp₁
  intro t ht
  have ht₀ : 0 ≤ t := (by norm_num : (0:ℝ) ≤ 1/2).trans ht.1
  have ht₂ : 0 ≤ 2-t := sub_nonneg.mpr ht.2
  have h₄ := (cyclicRatio_le_constant (by norm_num : (1:ℝ)<4) ht).trans
    (scalar_upper_w1000 4 (le_refl _) (by norm_num))
  have hd := cyclic_denominator_pos hp₁ ht₀
  have hd₄ := cyclic_denominator_pos (by norm_num : (1:ℝ)<4) ht₀
  rw [cyclicRatio,abs_of_nonneg ht₂,div_le_iff₀ hd₄] at h₄
  rw [cyclicRatio,abs_of_nonneg ht₂,div_le_iff₀ hd]
  have ha := (near_four_lp hp hp4 ![t,1,1]).1
  rw [← cyclicA_eq_norm ht₀, ← cyclicA_eq_norm ht₀] at ha
  have hb := (near_four_lp hp hp4 ![2,1-t,1-t]).2
  rw [← cyclicB_eq_norm p t, ← cyclicB_eq_norm 4 t] at hb
  have hc := mul_le_mul_of_nonneg_right (near_four_cyclic_power hp hp4).1 ht₂
  have hAL : (119/100:ℝ) ≤ cyclicA 4 t := by
    have hpow := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1/2) ht.1 (by norm_num : (0:ℝ) ≤ 4)
    have hsmall := le_rpow_of_pow_le (X := (119/100:ℝ)) (x := (33/16:ℝ))
      (by norm_num) 1 4 (by norm_num) (by norm_num)
    have hsmall' : (119/100:ℝ) ≤ (33/16:ℝ)^(1/4:ℝ) := by
      convert hsmall using 1 <;> norm_num
    unfold cyclicA
    apply hsmall'.trans
    apply Real.rpow_le_rpow (show 0 ≤ (33/16:ℝ) by norm_num) _ (show 0 ≤ (1/4:ℝ) by norm_num)
    norm_num [Real.rpow_natCast] at hpow ⊢
    linarith only [hpow]
  have hBU : cyclicB 4 t ≤ (21/10:ℝ) := by
    apply cyclicB_cap_from_power (a := 4) (H := 1) (by norm_num) (by norm_num) (le_refl _)
      (by norm_num) (by norm_num) (by norm_num)
    · exact abs_le.mpr ⟨by linarith only [ht.2],by linarith only [ht.1]⟩
    · norm_num [Real.rpow_natCast]
  norm_num [normError] at hb
  linarith only [h₄,ha,hb,hc,hAL,hBU]

private theorem failure_transfers_to_four {p : ℝ} (hp : explicitCutoff ≤ p) (hp4 : p ≤ 4)
    (x y z : Fin 3 → ℝ) (hS : lpNorm p x + lpNorm p y + lpNorm p z = 1)
    (hf : hlawkaDeficit p (cyclicConstant p) x y z < 0) :
    hlawkaDeficit 4 frameK x y z < 0 := by
  have hp₁ := (by norm_num : (1:ℝ) < explicitCutoff).trans_le hp
  have hK := near_four_cyclic_lower hp hp4
  have hK' : 0 ≤ frameK := by norm_num
  have hgap := one_quarter_le_gap hp₁ hp4 (x := x) (y := y) (z := z)
    (show frameK ≤ cyclicConstant p by
      exact (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1/1000000)).trans hK.le) hS hf
  have hgap₀ : 0 ≤ pairGapSum (lpNorm p) x y z := by linarith only [hgap]
  have hq : (1/1000000:ℝ) ≤ cyclicConstant p-frameK := by linarith only [hK]
  have hprod : (1/4000000:ℝ) ≤ (cyclicConstant p-frameK)*pairGapSum (lpNorm p) x y z := by
    calc
      _ = (1/1000000:ℝ)*(1/4) := by norm_num
      _ ≤ _ := mul_le_mul hq hgap (by norm_num) ((by norm_num : (0:ℝ) ≤ 1/1000000).trans hq)
  have hfp : hlawkaDeficit p frameK x y z < -(1/4000000:ℝ) := by
    rw [HlawkaSchatten.DiagonalConstruction.hlawkaDeficit_eq] at hf ⊢
    nlinarith only [hf,hprod]
  have hSdiff : lpNorm 4 x + lpNorm 4 y + lpNorm 4 z ≤ lpNorm p x + lpNorm p y + lpNorm p z := by
    linarith only [(near_four_lp hp hp4 x).1,(near_four_lp hp hp4 y).1,(near_four_lp hp hp4 z).1]
  have hSdelta := mul_le_mul_of_nonneg_left hSdiff (show 0 ≤ 2*frameK-1 by norm_num)
  have hT := (near_four_lp hp hp4 (x+y+z)).1
  let P4 := lpNorm 4 (x+y)+lpNorm 4 (x+z)+lpNorm 4 (y+z)
  let Pp := lpNorm p (x+y)+lpNorm p (x+z)+lpNorm p (y+z)
  have hP4 : P4 ≤ 2 := by
    have hxy := (near_four_lp hp hp4 (x+y)).1.trans (lpNorm_add hp₁.le x y)
    have hxz := (near_four_lp hp hp4 (x+z)).1.trans (lpNorm_add hp₁.le x z)
    have hyz := (near_four_lp hp hp4 (y+z)).1.trans (lpNorm_add hp₁.le y z)
    dsimp [P4]
    linarith only [hxy,hxz,hyz,hS]
  have hPc : Pp ≤ (1+normError)*P4 := by
    dsimp [Pp,P4]
    linarith only [(near_four_lp hp hp4 (x+y)).2,(near_four_lp hp hp4 (x+z)).2,
      (near_four_lp hp hp4 (y+z)).2]
  have hPdiff : Pp-P4 ≤ normError*2 := by
    have hh := mul_le_mul_of_nonneg_left hP4 (show 0 ≤ normError by norm_num)
    linarith only [hh,hPc]
  have hPd := mul_le_mul_of_nonneg_left hPdiff hK'
  have hnum : frameK*(normError*2) < (1/4000000:ℝ) := by norm_num
  dsimp [Pp,P4] at hPd
  unfold hlawkaDeficit at hfp ⊢
  norm_num [frameK,normError] at hSdelta hPd hnum hfp ⊢
  linarith only [hSdelta,hT,hPd,hnum,hfp]

private theorem fixed_four_failure_into_box (x y z : Fin 3 → ℝ)
    (hf : hlawkaDeficit 4 frameK x y z < 0)
    (hx : lpNorm 4 x ≤ lpNorm 4 (x+y+z)) (hy : lpNorm 4 y ≤ lpNorm 4 (x+y+z))
    (hz : lpNorm 4 z ≤ lpNorm 4 (x+y+z)) :
    ∃ r : ℝ, 0 < r ∧ ∃ c : Equiv.Perm (Fin 3), ∃ s : Fin 3 → Bool,
      enlargedBox (transform (Equiv.refl (Fin 3)) c s ![r • x,r • y,r • z]) := by
  have hK : 1 ≤ frameK := by norm_num
  have hp : (0:ℝ) < 4 := by norm_num
  have hnx := (Failure.failure_ne_zero (by norm_num : (1:ℝ) ≤ 4) hK x y z hf).1
  let S := lpNorm 4 x + lpNorm 4 y + lpNorm 4 z
  have hS : 0 < S := by
    dsimp [S]
    linarith only [lpNorm_pos hp hnx,lpNorm_nonneg 4 y,lpNorm_nonneg 4 z]
  let r := 1/S
  have hr : 0 < r := one_div_pos.mpr hS
  have hrS : r*S=1 := by dsimp [r]; field_simp
  have hSmul (c : ℝ) : c • x + c • y + c • z = c • (x+y+z) := by
    rw [smul_add,smul_add]
  have h1S : lpNorm 4 (r • x)+lpNorm 4 (r • y)+lpNorm 4 (r • z)=1 := by
    simp only [lpNorm_smul hp,abs_of_pos hr]
    simpa only [S, mul_add] using hrS
  have h1f : hlawkaDeficit 4 frameK (r • x) (r • y) (r • z) < 0 := by
    rw [Failure.hlawkaDeficit_smul hp, abs_of_pos hr]
    exact mul_neg_of_pos_of_neg hr hf
  have ht := Failure.normalized_failure_total_lt_q (by norm_num : (1:ℝ) < 4) hK
    (by norm_num : 0 < frameQ) (by norm_num) (near_four_envelope_bound hp (le_refl _))
    _ _ _ h1S h1f
  rw [hSmul,lpNorm_smul hp,abs_of_pos hr] at ht
  let R := 3*r
  have hR : 0 < R := by dsimp [R]; positivity
  have hRS : R*S=3 := by dsimp [R]; rw [mul_assoc,hrS,mul_one]
  let X : Matrix3 := ![R • x,R • y,R • z]
  have h3S : lpNorm 4 (R • x)+lpNorm 4 (R • y)+lpNorm 4 (R • z)=3 := by
    simp only [lpNorm_smul hp,abs_of_pos hR]
    simpa only [S, mul_add] using hRS
  have h3f : hlawkaDeficit 4 frameK (R • x) (R • y) (R • z) < 0 := by
    rw [Failure.hlawkaDeficit_smul hp,abs_of_pos hR]
    exact mul_neg_of_pos_of_neg hR hf
  have h3x : lpNorm 4 (R • x) ≤ lpNorm 4 (R • x+R • y+R • z) := by
    rw [hSmul,lpNorm_smul hp,lpNorm_smul hp,abs_of_pos hR]
    exact mul_le_mul_of_nonneg_left hx hR.le
  have h3y : lpNorm 4 (R • y) ≤ lpNorm 4 (R • x+R • y+R • z) := by
    rw [hSmul,lpNorm_smul hp,lpNorm_smul hp,abs_of_pos hR]
    exact mul_le_mul_of_nonneg_left hy hR.le
  have h3z : lpNorm 4 (R • z) ≤ lpNorm 4 (R • x+R • y+R • z) := by
    rw [hSmul,lpNorm_smul hp,lpNorm_smul hp,abs_of_pos hR]
    exact mul_le_mul_of_nonneg_left hz hR.le
  have h3t : lpNorm 4 (R • x+R • y+R • z) ≤ frameA := by
    rw [hSmul,lpNorm_smul hp,abs_of_pos hR]
    change r*lpNorm 4 (x+y+z) < (12389/20000:ℝ) at ht
    change 3*r*lpNorm 4 (x+y+z) ≤ (37167/20000:ℝ)
    linarith only [ht]
  have h3lin : lpNorm 4 (R • x+R • y+R • z)-frameK*
      (lpNorm 4 (R • y+R • z)+lpNorm 4 (R • x+R • z)+lpNorm 4 (R • x+R • y)) ≤ 3-6*frameK := by
    unfold hlawkaDeficit at h3f
    rw [h3S] at h3f
    linarith only [h3f]
  have hframe : RawFrame 4 frameK frameA X := by
    constructor
    · simpa [X,Fin.sum_univ_three] using h3S
    · intro j
      fin_cases j
      · simpa [X,total_eq] using h3x
      · simpa [X,total_eq] using h3y
      · simpa [X,total_eq] using h3z
    · have h : 1 ≤ lpNorm 4 (R • x + R • y + R • z) := by linarith only [h3x,h3y,h3z,h3S]
      simpa [X,total_eq] using h
    · simpa [X,total_eq] using h3t
    · simpa [X,total_eq,pair0,pair1,pair2,Fin.sum_univ_three] using h3lin
  obtain ⟨c,s,hB⟩ := rawFrame_four_oriented X hframe
  exact ⟨R,hR,c,s,hB⟩

private theorem lp_mono_coordinatewise (p : ℝ) (hp : 0 ≤ p)
    (x y : Fin 3 → ℝ) (h : ∀ i, ‖x i‖ ≤ ‖y i‖) : lpNorm p x ≤ lpNorm p y := by
  unfold lpNorm
  exact Real.rpow_le_rpow (by positivity)
    (Finset.sum_le_sum (fun i _ => Real.rpow_le_rpow (norm_nonneg _) (h i) hp)) (by positivity)

private theorem enlargedBox_dominant_total {p : ℝ} (hp : explicitCutoff ≤ p) (hp4 : p ≤ 4)
    (Y : Matrix3) (hB : enlargedBox Y) (j : Fin 3) : lpNorm p (Y j) < lpNorm p (total Y) := by
  have hR (i : Fin 3) : ‖Y j i‖ ≤ (83/100:ℝ) := by
    have h := hB j i
    rw [Real.norm_eq_abs]
    apply abs_le.mpr
    split_ifs at h <;> norm_num [u,ell,v,w] at h ⊢ <;> constructor <;> linarith only [h.1,h.2]
  have hT (i : Fin 3) : (24/25:ℝ) ≤ (total Y) i := by
    rw [total_eq]
    have h0 := hB 0 i; have h1 := hB 1 i; have h2 := hB 2 i
    fin_cases i <;> norm_num [Fin.ext_iff,enlargedBox,u,ell,v,w] at h0 h1 h2 ⊢ <;>
      linarith only [h0.1,h1.1,h2.1]
  have hR4 := lpNorm_le_card_root_mul (p := 4) (by norm_num) (by norm_num : 0 ≤ (83/100:ℝ)) (Y j) hR
  norm_num at hR4
  have hrow : lpNorm p (Y j) < (6/5:ℝ) := by
    have hh := (near_four_lp hp hp4 (Y j)).2.trans
      (mul_le_mul_of_nonneg_left hR4 (show 0 ≤ 1+normError by norm_num))
    have hroot : (3:ℝ)^(1/4:ℝ) ≤ (33/25:ℝ) := rpow_three_upper.trans (by norm_num)
    norm_num [normError] at hh
    linarith only [hh,hroot]
  have hT4 := lp_mono_coordinatewise 4 (by norm_num) (fun _ => 24/25) (total Y) (fun i => by
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ (24/25:ℝ) by norm_num)]
    exact (hT i).trans (le_abs_self _))
  rw [lpNorm_const (by norm_num : (0:ℝ)<4)] at hT4
  norm_num at hT4
  have hroot : (131/100:ℝ) ≤ (3:ℝ)^(1/4:ℝ) := by
    have h := le_rpow_of_pow_le (x := (3:ℝ)) (X := 131/100) (by norm_num) 1 4 (by norm_num) (by norm_num)
    simpa using h
  have htotal := (near_four_lp hp hp4 (total Y)).1
  linarith only [hrow,hT4,hroot,htotal]

private theorem scaled_orientation_dominance {p r : ℝ} (hp : explicitCutoff ≤ p) (hp4 : p ≤ 4)
    (hr : 0 < r) (c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) (x y z : Fin 3 → ℝ)
    (hB : enlargedBox (transform (Equiv.refl (Fin 3)) c s ![r • x,r • y,r • z])) :
    lpNorm p x < lpNorm p (x+y+z) ∧ lpNorm p y < lpNorm p (x+y+z) ∧
      lpNorm p z < lpNorm p (x+y+z) := by
  have hp₀ := (by norm_num : (0:ℝ) < explicitCutoff).trans_le hp
  let X : Matrix3 := ![r • x,r • y,r • z]
  let Y := transform (Equiv.refl (Fin 3)) c s X
  have hY (j : Fin 3) : lpNorm p (Y j) = lpNorm p (X j) := norm_transform p c s (X j)
  have hT : lpNorm p (total Y) = r * lpNorm p (x+y+z) := by
    change lpNorm p (total (transform (Equiv.refl (Fin 3)) c s X)) = _
    rw [total_transform,norm_transform,total_eq]
    change lpNorm p (r • x+r • y+r • z) = _
    rw [← smul_add,← smul_add,lpNorm_smul hp₀,abs_of_pos hr]
  have hD (j : Fin 3) : lpNorm p (X j) < r*lpNorm p (x+y+z) := by
    have h := enlargedBox_dominant_total hp hp4 Y hB j
    rwa [hY,hT] at h
  have h₀ := hD 0
  have h₁ := hD 1
  have h₂ := hD 2
  change lpNorm p (r • x) < _ at h₀
  change lpNorm p (r • y) < _ at h₁
  change lpNorm p (r • z) < _ at h₂
  simp only [lpNorm_smul hp₀, abs_of_pos hr] at h₀ h₁ h₂
  exact ⟨lt_of_mul_lt_mul_left h₀ hr.le,lt_of_mul_lt_mul_left h₁ hr.le,
    lt_of_mul_lt_mul_left h₂ hr.le⟩

private theorem no_larger_four_first {p : ℝ} (hp : explicitCutoff ≤ p) (hp4 : p ≤ 4)
    (x y z : Fin 3 → ℝ) (hf : hlawkaDeficit 4 frameK x y z < 0)
    (hxp : lpNorm p x ≤ lpNorm p (x+y+z))
    (hxy : lpNorm 4 y ≤ lpNorm 4 x) (hxz : lpNorm 4 z ≤ lpNorm 4 x) :
    lpNorm 4 x ≤ lpNorm 4 (x+y+z) := by
  by_contra! hx
  let u := -(x+y+z)
  have hs : u+y+z = -x := by dsimp [u]; abel
  have hxy' : u+y = -(x+z) := by dsimp [u]; abel
  have hxz' : u+z = -(x+y) := by dsimp [u]; abel
  have hu (a : ℝ) : lpNorm a u = lpNorm a (x+y+z) := lpNorm_neg a _
  have hh : hlawkaDeficit 4 frameK u y z = hlawkaDeficit 4 frameK x y z +
      (2*frameK-2)*(lpNorm 4 (x+y+z)-lpNorm 4 x) := by
    unfold hlawkaDeficit
    rw [hs,hxy',hxz',hu]
    simp only [lpNorm_neg]
    ring
  have hnew : hlawkaDeficit 4 frameK u y z < 0 := by
    rw [hh]
    exact add_neg_of_neg_of_nonpos hf
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr hx.le))
  obtain ⟨r,hr,c,s,hB⟩ := fixed_four_failure_into_box u y z hnew
    (by simpa only [hs,hu,lpNorm_neg] using hx.le)
    (by simpa only [hs,lpNorm_neg] using hxy)
    (by simpa only [hs,lpNorm_neg] using hxz)
  have hpDom := (scaled_orientation_dominance hp hp4 hr c s u y z hB).1
  rw [hs,hu,lpNorm_neg] at hpDom
  exact (not_lt_of_ge hxp) hpDom

private theorem largest_remains_four {p : ℝ} (hp : explicitCutoff ≤ p) (hp4 : p ≤ 4)
    (x y z : Fin 3 → ℝ) (hf : hlawkaDeficit 4 frameK x y z < 0)
    (hx : lpNorm p x ≤ lpNorm p (x+y+z)) (hy : lpNorm p y ≤ lpNorm p (x+y+z))
    (hz : lpNorm p z ≤ lpNorm p (x+y+z)) :
    lpNorm 4 x ≤ lpNorm 4 (x+y+z) ∧ lpNorm 4 y ≤ lpNorm 4 (x+y+z) ∧
      lpNorm 4 z ≤ lpNorm 4 (x+y+z) := by
  let N := fun i : Fin 3 => lpNorm 4 (![x,y,z] i)
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ N Finset.univ_nonempty
  have h0 := hi 0 (Finset.mem_univ _)
  have h1 := hi 1 (Finset.mem_univ _)
  have h2 := hi 2 (Finset.mem_univ _)
  have hmax : N i ≤ lpNorm 4 (x+y+z) := by
    fin_cases i
    · exact no_larger_four_first hp hp4 x y z hf hx h1 h2
    · rw [add_comm x y] at hy ⊢
      exact no_larger_four_first hp hp4 y x z
        (by rwa [Failure.hlawkaDeficit_swap_left]) hy h0 h2
    · have hsum : x+y+z = z+x+y := by abel
      rw [hsum] at hz ⊢
      exact no_larger_four_first hp hp4 z x y
        (by rwa [Failure.hlawkaDeficit_swap_left,Failure.hlawkaDeficit_swap_right]) hz h0 h1
  exact ⟨h0.trans hmax,h1.trans hmax,h2.trans hmax⟩

private theorem real_for_explicit_cutoff {p : ℝ} (hp : explicitCutoff ≤ p) (hp4 : p ≤ 4) :
    HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by
  have hp₁ := (by norm_num : (1:ℝ) < explicitCutoff).trans_le hp
  have hp₀ := zero_lt_one.trans hp₁
  have hmin := (by norm_num : nearMin ≤ explicitCutoff).trans hp
  have hK₁ := one_le_cyclicConstant hp₁
  have hKlo : frameK < cyclicConstant p :=
    (lt_add_of_pos_right frameK (by norm_num : 0 < (1/1000000:ℝ))).trans (near_four_cyclic_lower hp hp4)
  have hKhi := near_four_cyclic_upper hp hp4
  intro x y z
  by_contra h
  have hf : hlawkaDeficit p (cyclicConstant p) x y z < 0 := by
    rw [HlawkaSchatten.DiagonalConstruction.hlawkaDeficit_eq]
    exact sub_neg.mpr (lt_of_not_ge h)
  obtain ⟨x,y,z,hf,hS,hxp,hyp,hzp⟩ := exists_normalized_failure hp₀ hK₁ x y z hf
  have h4 := failure_transfers_to_four hp hp4 x y z hS hf
  obtain ⟨hx,hy,hz⟩ := largest_remains_four hp hp4 x y z h4 hxp hyp hzp
  obtain ⟨r,hr,c,s,hB⟩ := fixed_four_failure_into_box x y z h4 hx hy hz
  have hD := enlargedBox_nonnegative hmin hKlo hKhi _ hB
  change 0 ≤ hlawkaDeficit p (cyclicConstant p)
    (orient c (fun h => signValue (s h)) (r • x)) (orient c (fun h => signValue (s h)) (r • y))
      (orient c (fun h => signValue (s h)) (r • z)) at hD
  rw [hlawkaDeficit_orient p (cyclicConstant p) c _ _ _ _ (fun h => abs_signValue (s h)),
    Failure.hlawkaDeficit_smul hp₀, abs_of_pos hr] at hD
  exact (not_lt_of_ge hD) (mul_neg_of_pos_of_neg hr hf)

theorem cutoff_39999999_div_10000000 (p : ℝ) (hp : 39999999/10000000 ≤ p) :
    IsLeast {C : ℝ | ∀ n : ℕ, HasHlawkaConstant (lpNorm p : (Fin n → ℂ) → ℝ) C}
      (cyclicConstant p) := by
  by_cases h4 : 4 ≤ p
  · exact cutoff4 p h4
  · exact HlawkaSchatten.DiagonalCutoff21.complex_least_of_real_three p
      ((by norm_num : (1:ℝ) < explicitCutoff).trans_le hp) (real_for_explicit_cutoff hp (le_of_not_ge h4))

end
end HlawkaSchatten.DiagonalCutoff4

theorem solution : ∃ q : ℝ, 2 < q ∧ q < 4 ∧ ∀ p : ℝ, q ≤ p →
    IsLeast {C : ℝ | ∀ n : ℕ, HasHlawkaConstant (lpNorm p : (Fin n → ℂ) → ℝ) C}
      (cyclicConstant p) := by
  refine ⟨39999999/10000000, by norm_num, by norm_num, ?_⟩
  exact HlawkaSchatten.DiagonalCutoff4.cutoff_39999999_div_10000000

#print axioms solution
