-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff6.nonnegative_tails_e012
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-27T19:39:58.965989+00:00
-- url     : https://prove2.me/submissions/b2fc196b-b665-4cfc-863d-9e5537d92707

import Theorems.hex_82.hex_41.Thm_HlawkaSchatten_DiagonalCutoff6_sign_e012_c00_s0
import Theorems.hex_c8.hex_d3.Thm_HlawkaSchatten_DiagonalCutoff6_sign_e012_c01_s0
import Theorems.hex_15.hex_e4.Thm_HlawkaSchatten_DiagonalCutoff6_sign_e012_c02_s0
import Theorems.hex_79.hex_6b.Thm_HlawkaSchatten_DiagonalCutoff6_sign_e012_c03_s0
import Theorems.hex_ca.hex_ff.Thm_HlawkaSchatten_DiagonalCutoff6_sign_e012_c03_s1
import Theorems.hex_1e.hex_35.Thm_HlawkaSchatten_DiagonalCutoff6_sign_e012_c04_s0
import Theorems.hex_7e.hex_ce.Thm_HlawkaSchatten_DiagonalCutoff6_sign_e012_c05_s0
import Theorems.hex_b6.hex_e6.Thm_HlawkaSchatten_DiagonalCutoff6_sign_e012_c05_s1
import Theorems.hex_09.hex_35.Thm_HlawkaSchatten_DiagonalCutoff6_sign_e012_c06_s0
import Theorems.hex_3e.hex_d8.Thm_HlawkaSchatten_DiagonalCutoff6_sign_e012_c07_s0
import Theorems.hex_4b.hex_70.Thm_HlawkaSchatten_DiagonalCutoff6_sign_e012_c08_s0
import Theorems.hex_82.hex_9b.Thm_HlawkaSchatten_DiagonalCutoff6_sign_e012_c08_s1
import Theorems.hex_18.hex_ef.Thm_HlawkaSchatten_DiagonalCutoff6_sign_e012_c09_s0
import Theorems.hex_c6.hex_16.Thm_HlawkaSchatten_DiagonalCutoff6_sign_e012_c09_s1
import Theorems.hex_c8.hex_8b.Thm_HlawkaSchatten_DiagonalCutoff6_sign_e012_c10_s0
import Theorems.hex_c2.hex_ce.Thm_HlawkaSchatten_DiagonalCutoff6_sign_e012_c10_s1
import Theorems.hex_ce.hex_57.Thm_HlawkaSchatten_DiagonalCutoff6_sign_e012_c11_s0
import Theorems.hex_da.hex_55.Thm_HlawkaSchatten_DiagonalCutoff6_sign_e012_c12_s0
import Theorems.hex_5c.hex_10.Thm_HlawkaSchatten_DiagonalCutoff6_sign_e012_c12_s1
import Theorems.hex_4f.hex_2e.Thm_HlawkaSchatten_DiagonalCutoff6_sign_e012_c13_s0
import Theorems.hex_63.hex_f8.Thm_HlawkaSchatten_DiagonalCutoff6_sign_e012_c13_s1
import Theorems.hex_26.hex_7e.Thm_HlawkaSchatten_DiagonalCutoff6_sign_e012_c14_s0
import Theorems.hex_7b.hex_c4.Thm_HlawkaSchatten_DiagonalCutoff6_sign_e012_c14_s1
import Theorems.hex_03.hex_84.Thm_HlawkaSchatten_DiagonalCutoff6_sign_e012_c14_s2
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_db.hex_77.Def_HlawkaSchatten_DiagonalConstruction_Normalization
import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
import Theorems.hex_bc.hex_c2.Thm_HlawkaSchatten_DiagonalCutoff6_signed_majorant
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
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalCutoff6
open HlawkaSchatten.DiagonalConstruction
theorem exclude_e012_c00 (p : ℝ) (hpa : (15/2 : ℝ) ≤ p) (hpb : p ≤ (31/4 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (296283/100000 : ℝ) (8997/6250 : ℝ) (86373/100000 : ℝ) X)
    (sign0 : (X 1 1+X 2 1) ≤ 0)
    (sign1 : (X 1 2+X 2 2) ≤ 0)
    (sign2 : (X 0 0+X 2 0) ≤ 0)
    (sign3 : (X 0 2+X 2 2) ≤ 0)
    (sign4 : (X 0 0+X 1 0) ≤ 0)
    (sign5 : (X 0 1+X 1 1) ≤ 0)
    : False := by
  have r0 : ∀ i h, i ≠ h → |pair X i h| ≤ (1 : ℝ)*pair X i i := by
    intro i h _;simpa using hX.maximal i h
  exact HlawkaSchatten.DiagonalCutoff6.sign_e012_c00_s0 p hpa hpb X hX sign0 sign1 sign2 sign3 sign4 sign5 r0
theorem exclude_e012_c01 (p : ℝ) (hpa : (15/2 : ℝ) ≤ p) (hpb : p ≤ (31/4 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (296283/100000 : ℝ) (8997/6250 : ℝ) (86373/100000 : ℝ) X)
    (sign0 : (X 1 1+X 2 1) ≤ 0)
    (sign1 : (X 1 2+X 2 2) ≤ 0)
    (sign2 : (X 0 0+X 2 0) ≤ 0)
    (sign3 : (X 0 2+X 2 2) ≤ 0)
    (sign4 : (X 0 0+X 1 0) ≤ 0)
    (sign5 : 0 ≤ (X 0 1+X 1 1))
    : False := by
  have r0 : ∀ i h, i ≠ h → |pair X i h| ≤ (1 : ℝ)*pair X i i := by
    intro i h _;simpa using hX.maximal i h
  exact HlawkaSchatten.DiagonalCutoff6.sign_e012_c01_s0 p hpa hpb X hX sign0 sign1 sign2 sign3 sign4 sign5 r0
theorem exclude_e012_c02 (p : ℝ) (hpa : (15/2 : ℝ) ≤ p) (hpb : p ≤ (31/4 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (296283/100000 : ℝ) (8997/6250 : ℝ) (86373/100000 : ℝ) X)
    (sign0 : (X 1 1+X 2 1) ≤ 0)
    (sign1 : (X 1 2+X 2 2) ≤ 0)
    (sign2 : (X 0 0+X 2 0) ≤ 0)
    (sign3 : (X 0 2+X 2 2) ≤ 0)
    (sign4 : 0 ≤ (X 0 0+X 1 0))
    (sign5 : 0 ≤ (X 0 1+X 1 1))
    : False := by
  have r0 : ∀ i h, i ≠ h → |pair X i h| ≤ (1 : ℝ)*pair X i i := by
    intro i h _;simpa using hX.maximal i h
  exact HlawkaSchatten.DiagonalCutoff6.sign_e012_c02_s0 p hpa hpb X hX sign0 sign1 sign2 sign3 sign4 sign5 r0
theorem exclude_e012_c03 (p : ℝ) (hpa : (15/2 : ℝ) ≤ p) (hpb : p ≤ (31/4 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (296283/100000 : ℝ) (8997/6250 : ℝ) (86373/100000 : ℝ) X)
    (sign0 : (X 1 1+X 2 1) ≤ 0)
    (sign1 : (X 1 2+X 2 2) ≤ 0)
    (sign2 : (X 0 0+X 2 0) ≤ 0)
    (sign3 : 0 ≤ (X 0 2+X 2 2))
    (sign4 : (X 0 0+X 1 0) ≤ 0)
    (sign5 : 0 ≤ (X 0 1+X 1 1))
    : False := by
  have r0 : ∀ i h, i ≠ h → |pair X i h| ≤ (1 : ℝ)*pair X i i := by
    intro i h _;simpa using hX.maximal i h
  have r1 := HlawkaSchatten.DiagonalCutoff6.sign_e012_c03_s0 p hpa hpb X hX sign0 sign1 sign2 sign3 sign4 sign5 r0
  exact HlawkaSchatten.DiagonalCutoff6.sign_e012_c03_s1 p hpa hpb X hX sign0 sign1 sign2 sign3 sign4 sign5 r1
theorem exclude_e012_c04 (p : ℝ) (hpa : (15/2 : ℝ) ≤ p) (hpb : p ≤ (31/4 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (296283/100000 : ℝ) (8997/6250 : ℝ) (86373/100000 : ℝ) X)
    (sign0 : (X 1 1+X 2 1) ≤ 0)
    (sign1 : (X 1 2+X 2 2) ≤ 0)
    (sign2 : (X 0 0+X 2 0) ≤ 0)
    (sign3 : 0 ≤ (X 0 2+X 2 2))
    (sign4 : 0 ≤ (X 0 0+X 1 0))
    (sign5 : (X 0 1+X 1 1) ≤ 0)
    : False := by
  have r0 : ∀ i h, i ≠ h → |pair X i h| ≤ (1 : ℝ)*pair X i i := by
    intro i h _;simpa using hX.maximal i h
  exact HlawkaSchatten.DiagonalCutoff6.sign_e012_c04_s0 p hpa hpb X hX sign0 sign1 sign2 sign3 sign4 sign5 r0
theorem exclude_e012_c05 (p : ℝ) (hpa : (15/2 : ℝ) ≤ p) (hpb : p ≤ (31/4 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (296283/100000 : ℝ) (8997/6250 : ℝ) (86373/100000 : ℝ) X)
    (sign0 : (X 1 1+X 2 1) ≤ 0)
    (sign1 : (X 1 2+X 2 2) ≤ 0)
    (sign2 : (X 0 0+X 2 0) ≤ 0)
    (sign3 : 0 ≤ (X 0 2+X 2 2))
    (sign4 : 0 ≤ (X 0 0+X 1 0))
    (sign5 : 0 ≤ (X 0 1+X 1 1))
    : False := by
  have r0 : ∀ i h, i ≠ h → |pair X i h| ≤ (1 : ℝ)*pair X i i := by
    intro i h _;simpa using hX.maximal i h
  have r1 := HlawkaSchatten.DiagonalCutoff6.sign_e012_c05_s0 p hpa hpb X hX sign0 sign1 sign2 sign3 sign4 sign5 r0
  exact HlawkaSchatten.DiagonalCutoff6.sign_e012_c05_s1 p hpa hpb X hX sign0 sign1 sign2 sign3 sign4 sign5 r1
theorem exclude_e012_c06 (p : ℝ) (hpa : (15/2 : ℝ) ≤ p) (hpb : p ≤ (31/4 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (296283/100000 : ℝ) (8997/6250 : ℝ) (86373/100000 : ℝ) X)
    (sign0 : (X 1 1+X 2 1) ≤ 0)
    (sign1 : (X 1 2+X 2 2) ≤ 0)
    (sign2 : 0 ≤ (X 0 0+X 2 0))
    (sign3 : (X 0 2+X 2 2) ≤ 0)
    (sign4 : 0 ≤ (X 0 0+X 1 0))
    (sign5 : (X 0 1+X 1 1) ≤ 0)
    : False := by
  have r0 : ∀ i h, i ≠ h → |pair X i h| ≤ (1 : ℝ)*pair X i i := by
    intro i h _;simpa using hX.maximal i h
  exact HlawkaSchatten.DiagonalCutoff6.sign_e012_c06_s0 p hpa hpb X hX sign0 sign1 sign2 sign3 sign4 sign5 r0
theorem exclude_e012_c07 (p : ℝ) (hpa : (15/2 : ℝ) ≤ p) (hpb : p ≤ (31/4 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (296283/100000 : ℝ) (8997/6250 : ℝ) (86373/100000 : ℝ) X)
    (sign0 : (X 1 1+X 2 1) ≤ 0)
    (sign1 : (X 1 2+X 2 2) ≤ 0)
    (sign2 : 0 ≤ (X 0 0+X 2 0))
    (sign3 : (X 0 2+X 2 2) ≤ 0)
    (sign4 : 0 ≤ (X 0 0+X 1 0))
    (sign5 : 0 ≤ (X 0 1+X 1 1))
    : False := by
  have r0 : ∀ i h, i ≠ h → |pair X i h| ≤ (1 : ℝ)*pair X i i := by
    intro i h _;simpa using hX.maximal i h
  exact HlawkaSchatten.DiagonalCutoff6.sign_e012_c07_s0 p hpa hpb X hX sign0 sign1 sign2 sign3 sign4 sign5 r0
theorem exclude_e012_c08 (p : ℝ) (hpa : (15/2 : ℝ) ≤ p) (hpb : p ≤ (31/4 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (296283/100000 : ℝ) (8997/6250 : ℝ) (86373/100000 : ℝ) X)
    (sign0 : (X 1 1+X 2 1) ≤ 0)
    (sign1 : (X 1 2+X 2 2) ≤ 0)
    (sign2 : 0 ≤ (X 0 0+X 2 0))
    (sign3 : 0 ≤ (X 0 2+X 2 2))
    (sign4 : 0 ≤ (X 0 0+X 1 0))
    (sign5 : 0 ≤ (X 0 1+X 1 1))
    : False := by
  have r0 : ∀ i h, i ≠ h → |pair X i h| ≤ (1 : ℝ)*pair X i i := by
    intro i h _;simpa using hX.maximal i h
  have r1 := HlawkaSchatten.DiagonalCutoff6.sign_e012_c08_s0 p hpa hpb X hX sign0 sign1 sign2 sign3 sign4 sign5 r0
  exact HlawkaSchatten.DiagonalCutoff6.sign_e012_c08_s1 p hpa hpb X hX sign0 sign1 sign2 sign3 sign4 sign5 r1
theorem exclude_e012_c09 (p : ℝ) (hpa : (15/2 : ℝ) ≤ p) (hpb : p ≤ (31/4 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (296283/100000 : ℝ) (8997/6250 : ℝ) (86373/100000 : ℝ) X)
    (sign0 : (X 1 1+X 2 1) ≤ 0)
    (sign1 : 0 ≤ (X 1 2+X 2 2))
    (sign2 : (X 0 0+X 2 0) ≤ 0)
    (sign3 : 0 ≤ (X 0 2+X 2 2))
    (sign4 : (X 0 0+X 1 0) ≤ 0)
    (sign5 : 0 ≤ (X 0 1+X 1 1))
    : False := by
  have r0 : ∀ i h, i ≠ h → |pair X i h| ≤ (1 : ℝ)*pair X i i := by
    intro i h _;simpa using hX.maximal i h
  have r1 := HlawkaSchatten.DiagonalCutoff6.sign_e012_c09_s0 p hpa hpb X hX sign0 sign1 sign2 sign3 sign4 sign5 r0
  exact HlawkaSchatten.DiagonalCutoff6.sign_e012_c09_s1 p hpa hpb X hX sign0 sign1 sign2 sign3 sign4 sign5 r1
theorem exclude_e012_c10 (p : ℝ) (hpa : (15/2 : ℝ) ≤ p) (hpb : p ≤ (31/4 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (296283/100000 : ℝ) (8997/6250 : ℝ) (86373/100000 : ℝ) X)
    (sign0 : (X 1 1+X 2 1) ≤ 0)
    (sign1 : 0 ≤ (X 1 2+X 2 2))
    (sign2 : (X 0 0+X 2 0) ≤ 0)
    (sign3 : 0 ≤ (X 0 2+X 2 2))
    (sign4 : 0 ≤ (X 0 0+X 1 0))
    (sign5 : 0 ≤ (X 0 1+X 1 1))
    : False := by
  have r0 : ∀ i h, i ≠ h → |pair X i h| ≤ (1 : ℝ)*pair X i i := by
    intro i h _;simpa using hX.maximal i h
  have r1 := HlawkaSchatten.DiagonalCutoff6.sign_e012_c10_s0 p hpa hpb X hX sign0 sign1 sign2 sign3 sign4 sign5 r0
  exact HlawkaSchatten.DiagonalCutoff6.sign_e012_c10_s1 p hpa hpb X hX sign0 sign1 sign2 sign3 sign4 sign5 r1
theorem exclude_e012_c11 (p : ℝ) (hpa : (15/2 : ℝ) ≤ p) (hpb : p ≤ (31/4 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (296283/100000 : ℝ) (8997/6250 : ℝ) (86373/100000 : ℝ) X)
    (sign0 : (X 1 1+X 2 1) ≤ 0)
    (sign1 : 0 ≤ (X 1 2+X 2 2))
    (sign2 : 0 ≤ (X 0 0+X 2 0))
    (sign3 : (X 0 2+X 2 2) ≤ 0)
    (sign4 : (X 0 0+X 1 0) ≤ 0)
    (sign5 : 0 ≤ (X 0 1+X 1 1))
    : False := by
  have r0 : ∀ i h, i ≠ h → |pair X i h| ≤ (1 : ℝ)*pair X i i := by
    intro i h _;simpa using hX.maximal i h
  exact HlawkaSchatten.DiagonalCutoff6.sign_e012_c11_s0 p hpa hpb X hX sign0 sign1 sign2 sign3 sign4 sign5 r0
theorem exclude_e012_c12 (p : ℝ) (hpa : (15/2 : ℝ) ≤ p) (hpb : p ≤ (31/4 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (296283/100000 : ℝ) (8997/6250 : ℝ) (86373/100000 : ℝ) X)
    (sign0 : (X 1 1+X 2 1) ≤ 0)
    (sign1 : 0 ≤ (X 1 2+X 2 2))
    (sign2 : 0 ≤ (X 0 0+X 2 0))
    (sign3 : (X 0 2+X 2 2) ≤ 0)
    (sign4 : 0 ≤ (X 0 0+X 1 0))
    (sign5 : 0 ≤ (X 0 1+X 1 1))
    : False := by
  have r0 : ∀ i h, i ≠ h → |pair X i h| ≤ (1 : ℝ)*pair X i i := by
    intro i h _;simpa using hX.maximal i h
  have r1 := HlawkaSchatten.DiagonalCutoff6.sign_e012_c12_s0 p hpa hpb X hX sign0 sign1 sign2 sign3 sign4 sign5 r0
  exact HlawkaSchatten.DiagonalCutoff6.sign_e012_c12_s1 p hpa hpb X hX sign0 sign1 sign2 sign3 sign4 sign5 r1
theorem exclude_e012_c13 (p : ℝ) (hpa : (15/2 : ℝ) ≤ p) (hpb : p ≤ (31/4 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (296283/100000 : ℝ) (8997/6250 : ℝ) (86373/100000 : ℝ) X)
    (sign0 : (X 1 1+X 2 1) ≤ 0)
    (sign1 : 0 ≤ (X 1 2+X 2 2))
    (sign2 : 0 ≤ (X 0 0+X 2 0))
    (sign3 : 0 ≤ (X 0 2+X 2 2))
    (sign4 : 0 ≤ (X 0 0+X 1 0))
    (sign5 : (X 0 1+X 1 1) ≤ 0)
    : False := by
  have r0 : ∀ i h, i ≠ h → |pair X i h| ≤ (1 : ℝ)*pair X i i := by
    intro i h _;simpa using hX.maximal i h
  have r1 := HlawkaSchatten.DiagonalCutoff6.sign_e012_c13_s0 p hpa hpb X hX sign0 sign1 sign2 sign3 sign4 sign5 r0
  exact HlawkaSchatten.DiagonalCutoff6.sign_e012_c13_s1 p hpa hpb X hX sign0 sign1 sign2 sign3 sign4 sign5 r1
theorem exclude_e012_c14 (p : ℝ) (hpa : (15/2 : ℝ) ≤ p) (hpb : p ≤ (31/4 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (296283/100000 : ℝ) (8997/6250 : ℝ) (86373/100000 : ℝ) X)
    (sign0 : (X 1 1+X 2 1) ≤ 0)
    (sign1 : 0 ≤ (X 1 2+X 2 2))
    (sign2 : 0 ≤ (X 0 0+X 2 0))
    (sign3 : 0 ≤ (X 0 2+X 2 2))
    (sign4 : 0 ≤ (X 0 0+X 1 0))
    (sign5 : 0 ≤ (X 0 1+X 1 1))
    : False := by
  have r0 : ∀ i h, i ≠ h → |pair X i h| ≤ (1 : ℝ)*pair X i i := by
    intro i h _;simpa using hX.maximal i h
  have r1 := HlawkaSchatten.DiagonalCutoff6.sign_e012_c14_s0 p hpa hpb X hX sign0 sign1 sign2 sign3 sign4 sign5 r0
  have r2 := HlawkaSchatten.DiagonalCutoff6.sign_e012_c14_s1 p hpa hpb X hX sign0 sign1 sign2 sign3 sign4 sign5 r1
  exact HlawkaSchatten.DiagonalCutoff6.sign_e012_c14_s2 p hpa hpb X hX sign0 sign1 sign2 sign3 sign4 sign5 r2
theorem nonnegative_tails_e012 (p : ℝ) (hpa : (15/2 : ℝ) ≤ p) (hpb : p ≤ (31/4 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (296283/100000 : ℝ) (8997/6250 : ℝ) (86373/100000 : ℝ) X) :
    ∀ i h, i ≠ h → 0 ≤ pair X i h := by
  by_cases b0 : 0 ≤ (X 1 1+X 2 1)
  ·
    by_cases b1 : 0 ≤ (X 1 2+X 2 2)
    ·
      by_cases b2 : 0 ≤ (X 0 0+X 2 0)
      ·
        by_cases b3 : 0 ≤ (X 0 2+X 2 2)
        ·
          by_cases b4 : 0 ≤ (X 0 0+X 1 0)
          ·
            by_cases b5 : 0 ≤ (X 0 1+X 1 1)
            ·
              intro i h hij
              fin_cases i <;> fin_cases h <;> try contradiction
              · change 0 ≤ pair X 0 1
                simpa only [pair0,Pi.add_apply] using b0
              · change 0 ≤ pair X 0 2
                simpa only [pair0,Pi.add_apply] using b1
              · change 0 ≤ pair X 1 0
                simpa only [pair1,Pi.add_apply] using b2
              · change 0 ≤ pair X 1 2
                simpa only [pair1,Pi.add_apply] using b3
              · change 0 ≤ pair X 2 0
                simpa only [pair2,Pi.add_apply] using b4
              · change 0 ≤ pair X 2 1
                simpa only [pair2,Pi.add_apply] using b5
            ·
              exfalso
              apply exclude_e012_c14 p hpa hpb (relabel (Equiv.swap (0 : Fin 3) 2) X) (frame_relabel hX (Equiv.swap (0 : Fin 3) 2))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b5))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b4
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b3
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b2
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b1
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b0
          ·
            by_cases b5 : 0 ≤ (X 0 1+X 1 1)
            ·
              exfalso
              apply exclude_e012_c14 p hpa hpb (relabel ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2)) X) (frame_relabel hX ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2)))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b4))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b5
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b1
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b0
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b3
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b2
            ·
              exfalso
              apply exclude_e012_c08 p hpa hpb (relabel ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2)) X) (frame_relabel hX ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2)))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b4))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b5))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b1
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b0
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b3
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b2
        ·
          by_cases b4 : 0 ≤ (X 0 0+X 1 0)
          ·
            by_cases b5 : 0 ≤ (X 0 1+X 1 1)
            ·
              exfalso
              apply exclude_e012_c14 p hpa hpb (relabel ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1)) X) (frame_relabel hX ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1)))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b3))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b2
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b5
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b4
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b0
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b1
            ·
              exfalso
              apply exclude_e012_c10 p hpa hpb (relabel ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1)) X) (frame_relabel hX ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1)))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b3))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b2
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b5))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b4
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b0
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b1
          ·
            by_cases b5 : 0 ≤ (X 0 1+X 1 1)
            ·
              exfalso
              apply exclude_e012_c12 p hpa hpb (relabel ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1)) X) (frame_relabel hX ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1)))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b3))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b2
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b5
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b4))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b0
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b1
            ·
              exfalso
              apply exclude_e012_c05 p hpa hpb (relabel (Equiv.swap (0 : Fin 3) 2) X) (frame_relabel hX (Equiv.swap (0 : Fin 3) 2))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b5))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b4))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b3))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b2
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b1
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b0
      ·
        by_cases b3 : 0 ≤ (X 0 2+X 2 2)
        ·
          by_cases b4 : 0 ≤ (X 0 0+X 1 0)
          ·
            by_cases b5 : 0 ≤ (X 0 1+X 1 1)
            ·
              exfalso
              apply exclude_e012_c14 p hpa hpb (relabel (Equiv.swap (0 : Fin 3) 1) X) (frame_relabel hX (Equiv.swap (0 : Fin 3) 1))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b2))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b3
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b0
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b1
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b5
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b4
            ·
              exfalso
              apply exclude_e012_c12 p hpa hpb (relabel (Equiv.swap (0 : Fin 3) 2) X) (frame_relabel hX (Equiv.swap (0 : Fin 3) 2))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b5))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b4
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b3
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b2))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b1
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b0
          ·
            by_cases b5 : 0 ≤ (X 0 1+X 1 1)
            ·
              exfalso
              apply exclude_e012_c13 p hpa hpb (relabel (Equiv.swap (0 : Fin 3) 1) X) (frame_relabel hX (Equiv.swap (0 : Fin 3) 1))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b2))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b3
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b0
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b1
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b5
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b4))
            ·
              exfalso
              apply exclude_e012_c07 p hpa hpb (relabel (Equiv.swap (0 : Fin 3) 2) X) (frame_relabel hX (Equiv.swap (0 : Fin 3) 2))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b5))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b4))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b3
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b2))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b1
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b0
        ·
          by_cases b4 : 0 ≤ (X 0 0+X 1 0)
          ·
            by_cases b5 : 0 ≤ (X 0 1+X 1 1)
            ·
              exfalso
              apply exclude_e012_c08 p hpa hpb (relabel (Equiv.swap (0 : Fin 3) 1) X) (frame_relabel hX (Equiv.swap (0 : Fin 3) 1))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b2))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b3))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b0
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b1
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b5
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b4
            ·
              exfalso
              apply exclude_e012_c05 p hpa hpb (relabel ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1)) X) (frame_relabel hX ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1)))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b3))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b2))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b5))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b4
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b0
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b1
          ·
            by_cases b5 : 0 ≤ (X 0 1+X 1 1)
            ·
              exfalso
              apply exclude_e012_c07 p hpa hpb (relabel ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1)) X) (frame_relabel hX ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1)))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b3))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b2))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b5
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b4))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b0
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b1
            ·
              exfalso
              apply exclude_e012_c02 p hpa hpb (relabel ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1)) X) (frame_relabel hX ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1)))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b3))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b2))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b5))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b4))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b0
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b1
    ·
      by_cases b2 : 0 ≤ (X 0 0+X 2 0)
      ·
        by_cases b3 : 0 ≤ (X 0 2+X 2 2)
        ·
          by_cases b4 : 0 ≤ (X 0 0+X 1 0)
          ·
            by_cases b5 : 0 ≤ (X 0 1+X 1 1)
            ·
              exfalso
              apply exclude_e012_c14 p hpa hpb (relabel (Equiv.swap (1 : Fin 3) 2) X) (frame_relabel hX (Equiv.swap (1 : Fin 3) 2))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b1))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b0
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b4
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b5
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b2
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b3
            ·
              exfalso
              apply exclude_e012_c12 p hpa hpb (relabel (Equiv.swap (1 : Fin 3) 2) X) (frame_relabel hX (Equiv.swap (1 : Fin 3) 2))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b1))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b0
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b4
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b5))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b2
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b3
          ·
            by_cases b5 : 0 ≤ (X 0 1+X 1 1)
            ·
              exfalso
              apply exclude_e012_c10 p hpa hpb (relabel (Equiv.swap (1 : Fin 3) 2) X) (frame_relabel hX (Equiv.swap (1 : Fin 3) 2))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b1))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b0
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b4))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b5
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b2
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b3
            ·
              exfalso
              apply exclude_e012_c05 p hpa hpb (relabel ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2)) X) (frame_relabel hX ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2)))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b4))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b5))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b1))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b0
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b3
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b2
        ·
          by_cases b4 : 0 ≤ (X 0 0+X 1 0)
          ·
            by_cases b5 : 0 ≤ (X 0 1+X 1 1)
            ·
              exfalso
              apply exclude_e012_c13 p hpa hpb (relabel (Equiv.swap (1 : Fin 3) 2) X) (frame_relabel hX (Equiv.swap (1 : Fin 3) 2))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b1))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b0
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b4
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b5
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b2
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b3))
            ·
              exfalso
              apply exclude_e012_c09 p hpa hpb (relabel (Equiv.swap (0 : Fin 3) 2) X) (frame_relabel hX (Equiv.swap (0 : Fin 3) 2))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b5))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b4
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b3))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b2
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b1))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b0
          ·
            by_cases b5 : 0 ≤ (X 0 1+X 1 1)
            ·
              exfalso
              apply exclude_e012_c09 p hpa hpb (relabel ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2)) X) (frame_relabel hX ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2)))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b4))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b5
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b1))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b0
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b3))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b2
            ·
              exfalso
              apply exclude_e012_c03 p hpa hpb (relabel ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2)) X) (frame_relabel hX ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2)))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b4))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b5))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b1))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b0
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b3))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b2
      ·
        by_cases b3 : 0 ≤ (X 0 2+X 2 2)
        ·
          by_cases b4 : 0 ≤ (X 0 0+X 1 0)
          ·
            by_cases b5 : 0 ≤ (X 0 1+X 1 1)
            ·
              exfalso
              apply exclude_e012_c12 p hpa hpb (relabel (Equiv.swap (0 : Fin 3) 1) X) (frame_relabel hX (Equiv.swap (0 : Fin 3) 1))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b2))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b3
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b0
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b1))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b5
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b4
            ·
              exfalso
              apply exclude_e012_c11 p hpa hpb (relabel (Equiv.swap (1 : Fin 3) 2) X) (frame_relabel hX (Equiv.swap (1 : Fin 3) 2))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b1))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b0
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b4
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b5))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b2))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b3
          ·
            by_cases b5 : 0 ≤ (X 0 1+X 1 1)
            ·
              exfalso
              apply exclude_e012_c09 p hpa hpb (relabel (Equiv.swap (1 : Fin 3) 2) X) (frame_relabel hX (Equiv.swap (1 : Fin 3) 2))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b1))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b0
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b4))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b5
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b2))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b3
            ·
              exfalso
              apply exclude_e012_c04 p hpa hpb (relabel ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2)) X) (frame_relabel hX ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2)))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b4))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b5))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b1))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b0
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b3
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b2))
        ·
          by_cases b4 : 0 ≤ (X 0 0+X 1 0)
          ·
            by_cases b5 : 0 ≤ (X 0 1+X 1 1)
            ·
              exfalso
              apply exclude_e012_c07 p hpa hpb (relabel (Equiv.swap (0 : Fin 3) 1) X) (frame_relabel hX (Equiv.swap (0 : Fin 3) 1))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b2))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b3))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b0
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b1))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b5
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b4
            ·
              exfalso
              apply exclude_e012_c04 p hpa hpb (relabel ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1)) X) (frame_relabel hX ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1)))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b3))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b2))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b5))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b4
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b0
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b1))
          ·
            by_cases b5 : 0 ≤ (X 0 1+X 1 1)
            ·
              exfalso
              apply exclude_e012_c06 p hpa hpb (relabel (Equiv.swap (0 : Fin 3) 1) X) (frame_relabel hX (Equiv.swap (0 : Fin 3) 1))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b2))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b3))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b0
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b1))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b5
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b4))
            ·
              exfalso
              apply exclude_e012_c01 p hpa hpb (relabel (Equiv.swap (0 : Fin 3) 2) X) (frame_relabel hX (Equiv.swap (0 : Fin 3) 2))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b5))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b4))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b3))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b2))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b1))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b0
  ·
    by_cases b1 : 0 ≤ (X 1 2+X 2 2)
    ·
      by_cases b2 : 0 ≤ (X 0 0+X 2 0)
      ·
        by_cases b3 : 0 ≤ (X 0 2+X 2 2)
        ·
          by_cases b4 : 0 ≤ (X 0 0+X 1 0)
          ·
            by_cases b5 : 0 ≤ (X 0 1+X 1 1)
            ·
              exfalso
              apply exclude_e012_c14 p hpa hpb (relabel (Equiv.refl (Fin 3)) X) (frame_relabel hX (Equiv.refl (Fin 3)))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b0))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b1
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b2
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b3
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b4
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b5
            ·
              exfalso
              apply exclude_e012_c13 p hpa hpb (relabel (Equiv.refl (Fin 3)) X) (frame_relabel hX (Equiv.refl (Fin 3)))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b0))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b1
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b2
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b3
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b4
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b5))
          ·
            by_cases b5 : 0 ≤ (X 0 1+X 1 1)
            ·
              exfalso
              apply exclude_e012_c12 p hpa hpb (relabel ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2)) X) (frame_relabel hX ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2)))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b4))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b5
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b1
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b0))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b3
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b2
            ·
              exfalso
              apply exclude_e012_c07 p hpa hpb (relabel ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2)) X) (frame_relabel hX ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2)))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b4))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b5))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b1
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b0))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b3
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b2
        ·
          by_cases b4 : 0 ≤ (X 0 0+X 1 0)
          ·
            by_cases b5 : 0 ≤ (X 0 1+X 1 1)
            ·
              exfalso
              apply exclude_e012_c12 p hpa hpb (relabel (Equiv.refl (Fin 3)) X) (frame_relabel hX (Equiv.refl (Fin 3)))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b0))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b1
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b2
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b3))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b4
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b5
            ·
              exfalso
              apply exclude_e012_c09 p hpa hpb (relabel ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1)) X) (frame_relabel hX ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1)))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b3))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b2
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b5))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b4
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b0))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b1
          ·
            by_cases b5 : 0 ≤ (X 0 1+X 1 1)
            ·
              exfalso
              apply exclude_e012_c11 p hpa hpb (relabel (Equiv.refl (Fin 3)) X) (frame_relabel hX (Equiv.refl (Fin 3)))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b0))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b1
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b2
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b3))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b4))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b5
            ·
              exfalso
              apply exclude_e012_c04 p hpa hpb (relabel (Equiv.swap (0 : Fin 3) 2) X) (frame_relabel hX (Equiv.swap (0 : Fin 3) 2))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b5))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b4))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b3))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b2
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b1
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b0))
      ·
        by_cases b3 : 0 ≤ (X 0 2+X 2 2)
        ·
          by_cases b4 : 0 ≤ (X 0 0+X 1 0)
          ·
            by_cases b5 : 0 ≤ (X 0 1+X 1 1)
            ·
              exfalso
              apply exclude_e012_c10 p hpa hpb (relabel (Equiv.refl (Fin 3)) X) (frame_relabel hX (Equiv.refl (Fin 3)))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b0))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b1
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b2))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b3
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b4
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b5
            ·
              exfalso
              apply exclude_e012_c09 p hpa hpb (relabel (Equiv.swap (0 : Fin 3) 1) X) (frame_relabel hX (Equiv.swap (0 : Fin 3) 1))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b2))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b3
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b0))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b1
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b5))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b4
          ·
            by_cases b5 : 0 ≤ (X 0 1+X 1 1)
            ·
              exfalso
              apply exclude_e012_c09 p hpa hpb (relabel (Equiv.refl (Fin 3)) X) (frame_relabel hX (Equiv.refl (Fin 3)))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b0))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b1
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b2))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b3
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b4))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b5
            ·
              exfalso
              apply exclude_e012_c06 p hpa hpb (relabel ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2)) X) (frame_relabel hX ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2)))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b4))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b5))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b1
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b0))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b3
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b2))
        ·
          by_cases b4 : 0 ≤ (X 0 0+X 1 0)
          ·
            by_cases b5 : 0 ≤ (X 0 1+X 1 1)
            ·
              exfalso
              apply exclude_e012_c05 p hpa hpb (relabel (Equiv.swap (0 : Fin 3) 1) X) (frame_relabel hX (Equiv.swap (0 : Fin 3) 1))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b2))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b3))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b0))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b1
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b5
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b4
            ·
              exfalso
              apply exclude_e012_c03 p hpa hpb (relabel (Equiv.swap (0 : Fin 3) 1) X) (frame_relabel hX (Equiv.swap (0 : Fin 3) 1))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b2))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b3))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b0))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b1
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b5))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b4
          ·
            by_cases b5 : 0 ≤ (X 0 1+X 1 1)
            ·
              exfalso
              apply exclude_e012_c04 p hpa hpb (relabel (Equiv.swap (0 : Fin 3) 1) X) (frame_relabel hX (Equiv.swap (0 : Fin 3) 1))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b2))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b3))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b0))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b1
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b5
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b4))
            ·
              exfalso
              apply exclude_e012_c01 p hpa hpb (relabel ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1)) X) (frame_relabel hX ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1)))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b3))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b2))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b5))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b4))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b0))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b1
    ·
      by_cases b2 : 0 ≤ (X 0 0+X 2 0)
      ·
        by_cases b3 : 0 ≤ (X 0 2+X 2 2)
        ·
          by_cases b4 : 0 ≤ (X 0 0+X 1 0)
          ·
            by_cases b5 : 0 ≤ (X 0 1+X 1 1)
            ·
              exfalso
              apply exclude_e012_c08 p hpa hpb (relabel (Equiv.refl (Fin 3)) X) (frame_relabel hX (Equiv.refl (Fin 3)))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b0))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b1))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b2
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b3
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b4
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b5
            ·
              exfalso
              apply exclude_e012_c07 p hpa hpb (relabel (Equiv.swap (1 : Fin 3) 2) X) (frame_relabel hX (Equiv.swap (1 : Fin 3) 2))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b1))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b0))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b4
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b5))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b2
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b3
          ·
            by_cases b5 : 0 ≤ (X 0 1+X 1 1)
            ·
              exfalso
              apply exclude_e012_c05 p hpa hpb (relabel (Equiv.swap (1 : Fin 3) 2) X) (frame_relabel hX (Equiv.swap (1 : Fin 3) 2))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b1))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b0))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b4))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b5
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b2
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b3
            ·
              exfalso
              apply exclude_e012_c02 p hpa hpb (relabel (Equiv.swap (1 : Fin 3) 2) X) (frame_relabel hX (Equiv.swap (1 : Fin 3) 2))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b1))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b0))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b4))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b5))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b2
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b3
        ·
          by_cases b4 : 0 ≤ (X 0 0+X 1 0)
          ·
            by_cases b5 : 0 ≤ (X 0 1+X 1 1)
            ·
              exfalso
              apply exclude_e012_c07 p hpa hpb (relabel (Equiv.refl (Fin 3)) X) (frame_relabel hX (Equiv.refl (Fin 3)))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b0))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b1))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b2
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b3))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b4
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b5
            ·
              exfalso
              apply exclude_e012_c06 p hpa hpb (relabel (Equiv.refl (Fin 3)) X) (frame_relabel hX (Equiv.refl (Fin 3)))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b0))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b1))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b2
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b3))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b4
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b5))
          ·
            by_cases b5 : 0 ≤ (X 0 1+X 1 1)
            ·
              exfalso
              apply exclude_e012_c04 p hpa hpb (relabel (Equiv.swap (1 : Fin 3) 2) X) (frame_relabel hX (Equiv.swap (1 : Fin 3) 2))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b1))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b0))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b4))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b5
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b2
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b3))
            ·
              exfalso
              apply exclude_e012_c01 p hpa hpb (relabel ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2)) X) (frame_relabel hX ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2)))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b4))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b5))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b1))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b0))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b3))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b2
      ·
        by_cases b3 : 0 ≤ (X 0 2+X 2 2)
        ·
          by_cases b4 : 0 ≤ (X 0 0+X 1 0)
          ·
            by_cases b5 : 0 ≤ (X 0 1+X 1 1)
            ·
              exfalso
              apply exclude_e012_c05 p hpa hpb (relabel (Equiv.refl (Fin 3)) X) (frame_relabel hX (Equiv.refl (Fin 3)))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b0))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b1))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b2))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b3
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b4
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b5
            ·
              exfalso
              apply exclude_e012_c04 p hpa hpb (relabel (Equiv.refl (Fin 3)) X) (frame_relabel hX (Equiv.refl (Fin 3)))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b0))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b1))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b2))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b3
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b4
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b5))
          ·
            by_cases b5 : 0 ≤ (X 0 1+X 1 1)
            ·
              exfalso
              apply exclude_e012_c03 p hpa hpb (relabel (Equiv.refl (Fin 3)) X) (frame_relabel hX (Equiv.refl (Fin 3)))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b0))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b1))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b2))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b3
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b4))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b5
            ·
              exfalso
              apply exclude_e012_c01 p hpa hpb (relabel (Equiv.swap (1 : Fin 3) 2) X) (frame_relabel hX (Equiv.swap (1 : Fin 3) 2))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b1))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b0))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b4))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b5))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b2))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b3
        ·
          by_cases b4 : 0 ≤ (X 0 0+X 1 0)
          ·
            by_cases b5 : 0 ≤ (X 0 1+X 1 1)
            ·
              exfalso
              apply exclude_e012_c02 p hpa hpb (relabel (Equiv.refl (Fin 3)) X) (frame_relabel hX (Equiv.refl (Fin 3)))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b0))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b1))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b2))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b3))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b4
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b5
            ·
              exfalso
              apply exclude_e012_c01 p hpa hpb (relabel (Equiv.swap (0 : Fin 3) 1) X) (frame_relabel hX (Equiv.swap (0 : Fin 3) 1))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b2))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b3))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b0))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b1))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b5))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b4
          ·
            by_cases b5 : 0 ≤ (X 0 1+X 1 1)
            ·
              exfalso
              apply exclude_e012_c01 p hpa hpb (relabel (Equiv.refl (Fin 3)) X) (frame_relabel hX (Equiv.refl (Fin 3)))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b0))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b1))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b2))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b3))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b4))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using b5
            ·
              exfalso
              apply exclude_e012_c00 p hpa hpb (relabel (Equiv.refl (Fin 3)) X) (frame_relabel hX (Equiv.refl (Fin 3)))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b0))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b1))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b2))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b3))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b4))
              · simpa [relabel,Equiv.swap_apply_def,add_comm,add_left_comm,add_assoc] using (le_of_lt (lt_of_not_ge b5))

end HlawkaSchatten.DiagonalCutoff6


open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
theorem solution (p : ℝ) (hpa : (15/2 : ℝ) ≤ p) (hpb : p ≤ (31/4 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (296283/100000 : ℝ) (8997/6250 : ℝ) (86373/100000 : ℝ) X) :
    ∀ i h, i ≠ h → 0 ≤ pair X i h := by
  exact HlawkaSchatten.DiagonalCutoff6.nonnegative_tails_e012 p hpa hpb X hX

#print axioms solution
