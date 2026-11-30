-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.real_three_w1621
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-29T00:57:38.821196+00:00
-- url     : https://prove2.me/submissions/85872b8c-618d-456d-80bc-fa36fe8d777e

import Theorems.hex_1f.hex_b0.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1621_b0
import Theorems.hex_37.hex_79.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1621_b1
import Theorems.hex_5c.hex_9c.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1621_b2
import Theorems.hex_86.hex_23.Thm_HlawkaSchatten_DiagonalCutoff4_nonnegative_of_split_curvature_margins
import Theorems.hex_6e.hex_9c.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p014
import Theorems.hex_73.hex_35.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p015
import Theorems.hex_8d.hex_f2.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p005
import Theorems.hex_55.hex_11.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_scalar_distinct_p015
import Theorems.hex_2a.hex_10.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_scalar_repeated_p005
import Theorems.hex_c7.hex_84.Thm_HlawkaSchatten_DiagonalCutoff4_normalized_positive_of_localizations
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
namespace HlawkaSchatten.DiagonalConstruction
variable {ι : Type*} [Fintype ι]
theorem hlawkaDeficit_eq (p K : ℝ) (x y z : ι → ℝ) :
    hlawkaDeficit p K x y z =
      K * pairGapSum (lpNorm p) x y z - tripleGap (lpNorm p) x y z := by
  unfold hlawkaDeficit pairGapSum pairGap tripleGap
  ring
end HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 40000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle
namespace HlawkaSchatten.DiagonalCutoff4
theorem lower_support_w1621 (p : ℝ) (hpa : (4799/1024 : ℝ) ≤ p) (hpb : p ≤ (4803/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (4999364021/5000000000 : ℝ)*x 0 + (6026663/10000000000 : ℝ)*x 1 + (6026663/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4999364021/5000000000 : ℝ)^4803 ≤ (99983834059303/100000000000000 : ℝ)^3779 := by
    have hnat : (4999364021 : ℕ)^4803*100000000000000^3779 ≤ 99983834059303^3779*5000000000^4803 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4999364021 5000000000 99983834059303 100000000000000 4803 3779 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (6026663/10000000000 : ℝ)^4803 ≤ (2020740901/25000000000000 : ℝ)^3779 := by
    have hnat : (6026663 : ℕ)^4803*25000000000000^3779 ≤ 2020740901^3779*10000000000^4803 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6026663 10000000000 2020740901 25000000000000 4803 3779 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (6026663/10000000000 : ℝ)^4803 ≤ (2020740901/25000000000000 : ℝ)^3779 := by
    have hnat : (6026663 : ℕ)^4803*25000000000000^3779 ≤ 2020740901^3779*10000000000^4803 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6026663 10000000000 2020740901 25000000000000 4803 3779 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4803/1024 : ℝ)) 4803 3779 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4999364021/5000000000 : ℝ), (6026663/10000000000 : ℝ), (6026663/10000000000 : ℝ)] ![(99983834059303/100000000000000 : ℝ), (2020740901/25000000000000 : ℝ), (2020740901/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4999364021/5000000000 : ℝ)|^4803 ≤ (99983834059303/100000000000000 : ℝ)^3779
        have hw : |(4999364021/5000000000 : ℝ)|=(4999364021/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(6026663/10000000000 : ℝ)|^4803 ≤ (2020740901/25000000000000 : ℝ)^3779
        have hw : |(6026663/10000000000 : ℝ)|=(6026663/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(6026663/10000000000 : ℝ)|^4803 ≤ (2020740901/25000000000000 : ℝ)^3779
        have hw : |(6026663/10000000000 : ℝ)|=(6026663/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem scalar_lower_w1621 (p : ℝ) (hpa : (4799/1024 : ℝ) ≤ p) (hpb : p ≤ (4803/1024 : ℝ)) :
    (2183107/1250000 : ℝ) < cyclicConstant p := by
  have htpow : (146350129/200000000 : ℝ) ^ (4799/1024 : ℝ) ≤ (2313846552129451/10000000000000000 : ℝ) := by
    have hpowers : (146350129/200000000 : ℝ)^4799 ≤ (2313846552129451/10000000000000000 : ℝ)^1024 := by
      have hnat : (146350129 : ℕ)^4799*10000000000000000^1024 ≤ 2313846552129451^1024*200000000^4799 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        146350129 200000000 2313846552129451 10000000000000000 4799 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (146350129/200000000 : ℝ)) (X := (2313846552129451/10000000000000000 : ℝ)) (by norm_num) (by norm_num) 4799 1024 (by norm_num) hpowers
    exact h
  have hAU : (22313846552129451/10000000000000000 : ℝ) ≤ (2373602762492849/2000000000000000 : ℝ) ^ (4799/1024 : ℝ) := by
    have hpowers : (22313846552129451/10000000000000000 : ℝ)^1024 ≤ (2373602762492849/2000000000000000 : ℝ)^4799 := by
      have hnat : (22313846552129451 : ℕ)^1024*2000000000000000^4799 ≤ 2373602762492849^4799*10000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        22313846552129451 10000000000000000 2373602762492849 2000000000000000 1024 4799 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2373602762492849/2000000000000000 : ℝ)) (X := (22313846552129451/10000000000000000 : ℝ)) (by norm_num) 4799 1024 (by norm_num) hpowers
    exact h
  have hCU : (3 : ℝ) ^ (1024/4799 : ℝ) ≤ (50566986016269/40000000000000 : ℝ) := by
    have hpowers : (3 : ℝ)^1024 ≤ (50566986016269/40000000000000 : ℝ)^4799 := by
      have hnat : (3 : ℕ)^1024*40000000000000^4799 ≤ 50566986016269^4799*1^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        3 1 50566986016269 40000000000000 1024 4799 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (3 : ℝ)) (X := (50566986016269/40000000000000 : ℝ)) (by norm_num) (by norm_num) 1024 4799 (by norm_num) hpowers
    exact h
  have hA : cyclicA p (146350129/200000000 : ℝ) ≤ (2373602762492849/2000000000000000 : ℝ) := by
    apply cyclicA_cap_from_power (a := (4799/1024 : ℝ)) (by linarith only [hpa]) (by norm_num) hpa
      (by norm_num) (by norm_num) (by norm_num)
    have h : (146350129/200000000 : ℝ)^(4799/1024 : ℝ)+2 ≤ (2313846552129451/10000000000000000 : ℝ)+2 := add_le_add htpow (le_refl (2:ℝ))
    rw [show (2313846552129451/10000000000000000 : ℝ)+2=(22313846552129451/10000000000000000 : ℝ) by norm_num] at h
    exact h.trans hAU
  have hC : (3 : ℝ)^(1/p) ≤ (50566986016269/40000000000000 : ℝ) := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
      (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < (4799/1024 : ℝ)) hpa)
    rw [show (1:ℝ)/(4799/1024 : ℝ)=(1024/4799 : ℝ) by norm_num] at h
    exact h.trans hCU
  have hB : (2000068938092510473/1000000000000000000 : ℝ) ≤ cyclicB p (146350129/200000000 : ℝ) := by
    have h := lower_support_w1621 p hpa hpb ![2,1-(146350129/200000000 : ℝ),1-(146350129/200000000 : ℝ)]
    change (4999364021/5000000000 : ℝ)*2+(6026663/10000000000 : ℝ)*(1-(146350129/200000000 : ℝ))+(6026663/10000000000 : ℝ)*(1-(146350129/200000000 : ℝ)) ≤ lpNorm p ![2,1-(146350129/200000000 : ℝ),1-(146350129/200000000 : ℝ)] at h
    rw [cyclicB_eq_norm]
    norm_num at h ⊢
    linarith only [h]
  exact cyclicConstant_lower_from_bounds (by linarith only [hpa]) (by norm_num) (by norm_num)
    hA hC hB (by norm_num)
theorem upper_support_w1621_0 (p : ℝ) (hpa : (4799/1024 : ℝ) ≤ p) (hpb : p ≤ (4803/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (1645739417/10000000000 : ℝ)*x 0 + (5330827163/10000000000 : ℝ)*x 1 + (5330827163/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1645739417/10000000000 : ℝ)^4803 ≤ (2523234028323/25000000000000 : ℝ)^3779 := by
    have hnat : (1645739417 : ℕ)^4803*25000000000000^3779 ≤ 2523234028323^3779*10000000000^4803 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1645739417 10000000000 2523234028323 25000000000000 4803 3779 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5330827163/10000000000 : ℝ)^4803 ≤ (44953531939203/100000000000000 : ℝ)^3779 := by
    have hnat : (5330827163 : ℕ)^4803*100000000000000^3779 ≤ 44953531939203^3779*10000000000^4803 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5330827163 10000000000 44953531939203 100000000000000 4803 3779 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5330827163/10000000000 : ℝ)^4803 ≤ (44953531939203/100000000000000 : ℝ)^3779 := by
    have hnat : (5330827163 : ℕ)^4803*100000000000000^3779 ≤ 44953531939203^3779*10000000000^4803 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5330827163 10000000000 44953531939203 100000000000000 4803 3779 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4803/1024 : ℝ)) 4803 3779 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1645739417/10000000000 : ℝ), (5330827163/10000000000 : ℝ), (5330827163/10000000000 : ℝ)] ![(2523234028323/25000000000000 : ℝ), (44953531939203/100000000000000 : ℝ), (44953531939203/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1645739417/10000000000 : ℝ)|^4803 ≤ (2523234028323/25000000000000 : ℝ)^3779
        have hw : |(1645739417/10000000000 : ℝ)|=(1645739417/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5330827163/10000000000 : ℝ)|^4803 ≤ (44953531939203/100000000000000 : ℝ)^3779
        have hw : |(5330827163/10000000000 : ℝ)|=(5330827163/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5330827163/10000000000 : ℝ)|^4803 ≤ (44953531939203/100000000000000 : ℝ)^3779
        have hw : |(5330827163/10000000000 : ℝ)|=(5330827163/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem ratio_upper_w1621_0 (p t : ℝ) (hpa : (4799/1024 : ℝ) ≤ p) (hpb : p ≤ (4803/1024 : ℝ))
    (htlo : (1/2 : ℝ) ≤ t) (hthi : t ≤ (1 : ℝ)) : cyclicRatio p t ≤ (89/50 : ℝ) := by
  have hCL : (1263927872799/1000000000000 : ℝ) ≤ (3 : ℝ) ^ (1024/4803 : ℝ) := by
    have hpowers : (1263927872799/1000000000000 : ℝ)^4803 ≤ (3 : ℝ)^1024 := by
      have hnat : (1263927872799 : ℕ)^4803*1^1024 ≤ 3^1024*1000000000000^4803 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        1263927872799 1000000000000 3 1 4803 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (3 : ℝ)) (X := (1263927872799/1000000000000 : ℝ)) (by norm_num) 1024 4803 (by norm_num) hpowers
    exact h
  have hHpow : (1/2 : ℝ) ^ (4799/1024 : ℝ) ≤ (38834334753577/1000000000000000 : ℝ) := by
    have hpowers : (1/2 : ℝ)^4799 ≤ (38834334753577/1000000000000000 : ℝ)^1024 := by
      have hnat : (1 : ℕ)^4799*1000000000000000^1024 ≤ 38834334753577^1024*2^4799 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        1 2 38834334753577 1000000000000000 4799 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (1/2 : ℝ)) (X := (38834334753577/1000000000000000 : ℝ)) (by norm_num) (by norm_num) 4799 1024 (by norm_num) hpowers
    exact h
  have hTwopow : (2 : ℝ) ^ (4799/1024 : ℝ) ≤ (128752044594750191/5000000000000000 : ℝ) := by
    have hpowers : (2 : ℝ)^4799 ≤ (128752044594750191/5000000000000000 : ℝ)^1024 := by
      have hnat : (2 : ℕ)^4799*5000000000000000^1024 ≤ 128752044594750191^1024*1^4799 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2 1 128752044594750191 5000000000000000 4799 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (2 : ℝ)) (X := (128752044594750191/5000000000000000 : ℝ)) (by norm_num) (by norm_num) 4799 1024 (by norm_num) hpowers
    exact h
  have hBU : (129140387942285961/5000000000000000 : ℝ) ≤ (1250803537901333/625000000000000 : ℝ) ^ (4799/1024 : ℝ) := by
    have hpowers : (129140387942285961/5000000000000000 : ℝ)^1024 ≤ (1250803537901333/625000000000000 : ℝ)^4799 := by
      have hnat : (129140387942285961 : ℕ)^1024*625000000000000^4799 ≤ 1250803537901333^4799*5000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        129140387942285961 5000000000000000 1250803537901333 625000000000000 1024 4799 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (1250803537901333/625000000000000 : ℝ)) (X := (129140387942285961/5000000000000000 : ℝ)) (by norm_num) 4799 1024 (by norm_num) hpowers
    exact h
  have hA : (1645739417/10000000000 : ℝ)*t+(5330827163/5000000000 : ℝ) ≤ cyclicA p t := by
    have h := upper_support_w1621_0 p hpa hpb ![t,1,1]
    change (1645739417/10000000000 : ℝ)*t+(5330827163/10000000000 : ℝ)*1+(5330827163/10000000000 : ℝ)*1 ≤ lpNorm p ![t,1,1] at h
    rw [cyclicA_eq_norm (by linarith only [htlo] : 0 ≤ t)]
    norm_num at h ⊢
    linarith only [h]
  have hC : (1263927872799/1000000000000 : ℝ) ≤ (3 : ℝ)^(1/p) := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
      (one_div_le_one_div_of_le (by linarith only [hpa] : (0 : ℝ) < p) hpb)
    rw [show (1:ℝ)/(4803/1024 : ℝ)=(1024/4803 : ℝ) by norm_num] at h
    exact hCL.trans h
  have hB : cyclicB p t ≤ (1250803537901333/625000000000000 : ℝ) := by
    apply cyclicB_cap_from_power (a := (4799/1024 : ℝ)) (H := (1/2 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num)
    · exact abs_le.mpr ⟨by linarith only [htlo,hthi],by linarith only [htlo,hthi]⟩
    · have hb : (128752044594750191/5000000000000000 : ℝ)+2*(38834334753577/1000000000000000 : ℝ) ≤ (1250803537901333/625000000000000 : ℝ)^(4799/1024 : ℝ) := by
        rw [show (128752044594750191/5000000000000000 : ℝ)+2*(38834334753577/1000000000000000 : ℝ)=(129140387942285961/5000000000000000 : ℝ) by norm_num]
        exact hBU
      have hh := sum_two_bounds hTwopow hHpow hb
      simpa only [add_comm] using hh
  apply cyclicRatio_upper_from_affine (by linarith only [hpa]) ⟨by linarith only [htlo,hthi],by linarith only [htlo,hthi]⟩ (by norm_num) hA hC hB
  norm_num
  linarith only [htlo,hthi]
theorem upper_support_w1621_1 (p : ℝ) (hpa : (4799/1024 : ℝ) ≤ p) (hpb : p ≤ (4803/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (4213092909/10000000000 : ℝ)*x 0 + (4213092909/10000000000 : ℝ)*x 1 + (4213092909/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4213092909/10000000000 : ℝ)^4803 ≤ (3333333333/10000000000 : ℝ)^3779 := by
    have hnat : (4213092909 : ℕ)^4803*10000000000^3779 ≤ 3333333333^3779*10000000000^4803 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4213092909 10000000000 3333333333 10000000000 4803 3779 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4213092909/10000000000 : ℝ)^4803 ≤ (3333333333/10000000000 : ℝ)^3779 := by
    have hnat : (4213092909 : ℕ)^4803*10000000000^3779 ≤ 3333333333^3779*10000000000^4803 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4213092909 10000000000 3333333333 10000000000 4803 3779 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4213092909/10000000000 : ℝ)^4803 ≤ (3333333333/10000000000 : ℝ)^3779 := by
    have hnat : (4213092909 : ℕ)^4803*10000000000^3779 ≤ 3333333333^3779*10000000000^4803 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4213092909 10000000000 3333333333 10000000000 4803 3779 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4803/1024 : ℝ)) 4803 3779 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4213092909/10000000000 : ℝ), (4213092909/10000000000 : ℝ), (4213092909/10000000000 : ℝ)] ![(3333333333/10000000000 : ℝ), (3333333333/10000000000 : ℝ), (3333333333/10000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4213092909/10000000000 : ℝ)|^4803 ≤ (3333333333/10000000000 : ℝ)^3779
        have hw : |(4213092909/10000000000 : ℝ)|=(4213092909/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4213092909/10000000000 : ℝ)|^4803 ≤ (3333333333/10000000000 : ℝ)^3779
        have hw : |(4213092909/10000000000 : ℝ)|=(4213092909/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4213092909/10000000000 : ℝ)|^4803 ≤ (3333333333/10000000000 : ℝ)^3779
        have hw : |(4213092909/10000000000 : ℝ)|=(4213092909/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem ratio_upper_w1621_1 (p t : ℝ) (hpa : (4799/1024 : ℝ) ≤ p) (hpb : p ≤ (4803/1024 : ℝ))
    (htlo : (1 : ℝ) ≤ t) (hthi : t ≤ (3/2 : ℝ)) : cyclicRatio p t ≤ (89/50 : ℝ) := by
  have hCL : (1263927872799/1000000000000 : ℝ) ≤ (3 : ℝ) ^ (1024/4803 : ℝ) := by
    have hpowers : (1263927872799/1000000000000 : ℝ)^4803 ≤ (3 : ℝ)^1024 := by
      have hnat : (1263927872799 : ℕ)^4803*1^1024 ≤ 3^1024*1000000000000^4803 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        1263927872799 1000000000000 3 1 4803 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (3 : ℝ)) (X := (1263927872799/1000000000000 : ℝ)) (by norm_num) 1024 4803 (by norm_num) hpowers
    exact h
  have hHpow : (1/2 : ℝ) ^ (4799/1024 : ℝ) ≤ (38834334753577/1000000000000000 : ℝ) := by
    have hpowers : (1/2 : ℝ)^4799 ≤ (38834334753577/1000000000000000 : ℝ)^1024 := by
      have hnat : (1 : ℕ)^4799*1000000000000000^1024 ≤ 38834334753577^1024*2^4799 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        1 2 38834334753577 1000000000000000 4799 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (1/2 : ℝ)) (X := (38834334753577/1000000000000000 : ℝ)) (by norm_num) (by norm_num) 4799 1024 (by norm_num) hpowers
    exact h
  have hTwopow : (2 : ℝ) ^ (4799/1024 : ℝ) ≤ (128752044594750191/5000000000000000 : ℝ) := by
    have hpowers : (2 : ℝ)^4799 ≤ (128752044594750191/5000000000000000 : ℝ)^1024 := by
      have hnat : (2 : ℕ)^4799*5000000000000000^1024 ≤ 128752044594750191^1024*1^4799 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2 1 128752044594750191 5000000000000000 4799 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (2 : ℝ)) (X := (128752044594750191/5000000000000000 : ℝ)) (by norm_num) (by norm_num) 4799 1024 (by norm_num) hpowers
    exact h
  have hBU : (129140387942285961/5000000000000000 : ℝ) ≤ (1250803537901333/625000000000000 : ℝ) ^ (4799/1024 : ℝ) := by
    have hpowers : (129140387942285961/5000000000000000 : ℝ)^1024 ≤ (1250803537901333/625000000000000 : ℝ)^4799 := by
      have hnat : (129140387942285961 : ℕ)^1024*625000000000000^4799 ≤ 1250803537901333^4799*5000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        129140387942285961 5000000000000000 1250803537901333 625000000000000 1024 4799 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (1250803537901333/625000000000000 : ℝ)) (X := (129140387942285961/5000000000000000 : ℝ)) (by norm_num) 4799 1024 (by norm_num) hpowers
    exact h
  have hA : (4213092909/10000000000 : ℝ)*t+(4213092909/5000000000 : ℝ) ≤ cyclicA p t := by
    have h := upper_support_w1621_1 p hpa hpb ![t,1,1]
    change (4213092909/10000000000 : ℝ)*t+(4213092909/10000000000 : ℝ)*1+(4213092909/10000000000 : ℝ)*1 ≤ lpNorm p ![t,1,1] at h
    rw [cyclicA_eq_norm (by linarith only [htlo] : 0 ≤ t)]
    norm_num at h ⊢
    linarith only [h]
  have hC : (1263927872799/1000000000000 : ℝ) ≤ (3 : ℝ)^(1/p) := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
      (one_div_le_one_div_of_le (by linarith only [hpa] : (0 : ℝ) < p) hpb)
    rw [show (1:ℝ)/(4803/1024 : ℝ)=(1024/4803 : ℝ) by norm_num] at h
    exact hCL.trans h
  have hB : cyclicB p t ≤ (1250803537901333/625000000000000 : ℝ) := by
    apply cyclicB_cap_from_power (a := (4799/1024 : ℝ)) (H := (1/2 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num)
    · exact abs_le.mpr ⟨by linarith only [htlo,hthi],by linarith only [htlo,hthi]⟩
    · have hb : (128752044594750191/5000000000000000 : ℝ)+2*(38834334753577/1000000000000000 : ℝ) ≤ (1250803537901333/625000000000000 : ℝ)^(4799/1024 : ℝ) := by
        rw [show (128752044594750191/5000000000000000 : ℝ)+2*(38834334753577/1000000000000000 : ℝ)=(129140387942285961/5000000000000000 : ℝ) by norm_num]
        exact hBU
      have hh := sum_two_bounds hTwopow hHpow hb
      simpa only [add_comm] using hh
  apply cyclicRatio_upper_from_affine (by linarith only [hpa]) ⟨by linarith only [htlo,hthi],by linarith only [htlo,hthi]⟩ (by norm_num) hA hC hB
  norm_num
  linarith only [htlo,hthi]
theorem upper_support_w1621_2 (p : ℝ) (hpa : (4799/1024 : ℝ) ≤ p) (hpb : p ≤ (4803/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (81417581/100000000 : ℝ)*x 0 + (1823332129/10000000000 : ℝ)*x 1 + (1823332129/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (81417581/100000000 : ℝ)^4803 ≤ (38503074111931/50000000000000 : ℝ)^3779 := by
    have hnat : (81417581 : ℕ)^4803*50000000000000^3779 ≤ 38503074111931^3779*100000000^4803 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      81417581 100000000 38503074111931 50000000000000 4803 3779 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1823332129/10000000000 : ℝ)^4803 ≤ (459877035439/4000000000000 : ℝ)^3779 := by
    have hnat : (1823332129 : ℕ)^4803*4000000000000^3779 ≤ 459877035439^3779*10000000000^4803 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1823332129 10000000000 459877035439 4000000000000 4803 3779 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1823332129/10000000000 : ℝ)^4803 ≤ (459877035439/4000000000000 : ℝ)^3779 := by
    have hnat : (1823332129 : ℕ)^4803*4000000000000^3779 ≤ 459877035439^3779*10000000000^4803 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1823332129 10000000000 459877035439 4000000000000 4803 3779 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4803/1024 : ℝ)) 4803 3779 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(81417581/100000000 : ℝ), (1823332129/10000000000 : ℝ), (1823332129/10000000000 : ℝ)] ![(38503074111931/50000000000000 : ℝ), (459877035439/4000000000000 : ℝ), (459877035439/4000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(81417581/100000000 : ℝ)|^4803 ≤ (38503074111931/50000000000000 : ℝ)^3779
        have hw : |(81417581/100000000 : ℝ)|=(81417581/100000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1823332129/10000000000 : ℝ)|^4803 ≤ (459877035439/4000000000000 : ℝ)^3779
        have hw : |(1823332129/10000000000 : ℝ)|=(1823332129/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1823332129/10000000000 : ℝ)|^4803 ≤ (459877035439/4000000000000 : ℝ)^3779
        have hw : |(1823332129/10000000000 : ℝ)|=(1823332129/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem ratio_upper_w1621_2 (p t : ℝ) (hpa : (4799/1024 : ℝ) ≤ p) (hpb : p ≤ (4803/1024 : ℝ))
    (htlo : (3/2 : ℝ) ≤ t) (hthi : t ≤ (2 : ℝ)) : cyclicRatio p t ≤ (89/50 : ℝ) := by
  have hCL : (1263927872799/1000000000000 : ℝ) ≤ (3 : ℝ) ^ (1024/4803 : ℝ) := by
    have hpowers : (1263927872799/1000000000000 : ℝ)^4803 ≤ (3 : ℝ)^1024 := by
      have hnat : (1263927872799 : ℕ)^4803*1^1024 ≤ 3^1024*1000000000000^4803 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        1263927872799 1000000000000 3 1 4803 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (3 : ℝ)) (X := (1263927872799/1000000000000 : ℝ)) (by norm_num) 1024 4803 (by norm_num) hpowers
    exact h
  have hHpow : (1 : ℝ) ^ (4799/1024 : ℝ) ≤ (1 : ℝ) := by
    have hpowers : (1 : ℝ)^4799 ≤ (1 : ℝ)^1024 := by
      have hnat : (1 : ℕ)^4799*1^1024 ≤ 1^1024*1^4799 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        1 1 1 1 4799 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (1 : ℝ)) (X := (1 : ℝ)) (by norm_num) (by norm_num) 4799 1024 (by norm_num) hpowers
    exact h
  have hTwopow : (2 : ℝ) ^ (4799/1024 : ℝ) ≤ (128752044594750191/5000000000000000 : ℝ) := by
    have hpowers : (2 : ℝ)^4799 ≤ (128752044594750191/5000000000000000 : ℝ)^1024 := by
      have hnat : (2 : ℕ)^4799*5000000000000000^1024 ≤ 128752044594750191^1024*1^4799 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2 1 128752044594750191 5000000000000000 4799 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (2 : ℝ)) (X := (128752044594750191/5000000000000000 : ℝ)) (by norm_num) (by norm_num) 4799 1024 (by norm_num) hpowers
    exact h
  have hBU : (138752044594750191/5000000000000000 : ℝ) ≤ (5080443625013321/2500000000000000 : ℝ) ^ (4799/1024 : ℝ) := by
    have hpowers : (138752044594750191/5000000000000000 : ℝ)^1024 ≤ (5080443625013321/2500000000000000 : ℝ)^4799 := by
      have hnat : (138752044594750191 : ℕ)^1024*2500000000000000^4799 ≤ 5080443625013321^4799*5000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        138752044594750191 5000000000000000 5080443625013321 2500000000000000 1024 4799 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5080443625013321/2500000000000000 : ℝ)) (X := (138752044594750191/5000000000000000 : ℝ)) (by norm_num) 4799 1024 (by norm_num) hpowers
    exact h
  have hA : (81417581/100000000 : ℝ)*t+(1823332129/5000000000 : ℝ) ≤ cyclicA p t := by
    have h := upper_support_w1621_2 p hpa hpb ![t,1,1]
    change (81417581/100000000 : ℝ)*t+(1823332129/10000000000 : ℝ)*1+(1823332129/10000000000 : ℝ)*1 ≤ lpNorm p ![t,1,1] at h
    rw [cyclicA_eq_norm (by linarith only [htlo] : 0 ≤ t)]
    norm_num at h ⊢
    linarith only [h]
  have hC : (1263927872799/1000000000000 : ℝ) ≤ (3 : ℝ)^(1/p) := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
      (one_div_le_one_div_of_le (by linarith only [hpa] : (0 : ℝ) < p) hpb)
    rw [show (1:ℝ)/(4803/1024 : ℝ)=(1024/4803 : ℝ) by norm_num] at h
    exact hCL.trans h
  have hB : cyclicB p t ≤ (5080443625013321/2500000000000000 : ℝ) := by
    apply cyclicB_cap_from_power (a := (4799/1024 : ℝ)) (H := (1 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num)
    · exact abs_le.mpr ⟨by linarith only [htlo,hthi],by linarith only [htlo,hthi]⟩
    · have hb : (128752044594750191/5000000000000000 : ℝ)+2*(1 : ℝ) ≤ (5080443625013321/2500000000000000 : ℝ)^(4799/1024 : ℝ) := by
        rw [show (128752044594750191/5000000000000000 : ℝ)+2*(1 : ℝ)=(138752044594750191/5000000000000000 : ℝ) by norm_num]
        exact hBU
      have hh := sum_two_bounds hTwopow hHpow hb
      simpa only [add_comm] using hh
  apply cyclicRatio_upper_from_affine (by linarith only [hpa]) ⟨by linarith only [htlo,hthi],by linarith only [htlo,hthi]⟩ (by norm_num) hA hC hB
  norm_num
  linarith only [htlo,hthi]
theorem scalar_upper_w1621 (p : ℝ) (hpa : (4799/1024 : ℝ) ≤ p) (hpb : p ≤ (4803/1024 : ℝ)) : cyclicConstant p ≤ (89/50 : ℝ) := by
  apply cyclicConstant_upper_of_ratios (by linarith)
  intro t ht
  by_cases ht1 : t ≤ 1
  · exact ratio_upper_w1621_0 p t hpa hpb ht.1 ht1
  by_cases ht2 : t ≤ 3/2
  · exact ratio_upper_w1621_1 p t hpa hpb (by linarith) ht2
  exact ratio_upper_w1621_2 p t hpa hpb (by linarith) ht.2
end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 40000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle
namespace HlawkaSchatten.DiagonalCutoff4
theorem lower_support_w4864 (p : ℝ) (hpa : (75/16 : ℝ) ≤ p) (hpb : p ≤ (4803/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (4999363897/5000000000 : ℝ)*x 0 + (1506897/2500000000 : ℝ)*x 1 + (1506897/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4999363897/5000000000 : ℝ)^4803 ≤ (24995957726851/25000000000000 : ℝ)^3779 := by
    have hnat : (4999363897 : ℕ)^4803*25000000000000^3779 ≤ 24995957726851^3779*5000000000^4803 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4999363897 5000000000 24995957726851 25000000000000 4803 3779 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1506897/2500000000 : ℝ)^4803 ≤ (8084540417/100000000000000 : ℝ)^3779 := by
    have hnat : (1506897 : ℕ)^4803*100000000000000^3779 ≤ 8084540417^3779*2500000000^4803 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1506897 2500000000 8084540417 100000000000000 4803 3779 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1506897/2500000000 : ℝ)^4803 ≤ (8084540417/100000000000000 : ℝ)^3779 := by
    have hnat : (1506897 : ℕ)^4803*100000000000000^3779 ≤ 8084540417^3779*2500000000^4803 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1506897 2500000000 8084540417 100000000000000 4803 3779 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4803/1024 : ℝ)) 4803 3779 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4999363897/5000000000 : ℝ), (1506897/2500000000 : ℝ), (1506897/2500000000 : ℝ)] ![(24995957726851/25000000000000 : ℝ), (8084540417/100000000000000 : ℝ), (8084540417/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4999363897/5000000000 : ℝ)|^4803 ≤ (24995957726851/25000000000000 : ℝ)^3779
        have hw : |(4999363897/5000000000 : ℝ)|=(4999363897/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1506897/2500000000 : ℝ)|^4803 ≤ (8084540417/100000000000000 : ℝ)^3779
        have hw : |(1506897/2500000000 : ℝ)|=(1506897/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1506897/2500000000 : ℝ)|^4803 ≤ (8084540417/100000000000000 : ℝ)^3779
        have hw : |(1506897/2500000000 : ℝ)|=(1506897/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem scalar_lower_w4864 (p : ℝ) (hpa : (75/16 : ℝ) ≤ p) (hpb : p ≤ (4803/1024 : ℝ)) :
    (174659/100000 : ℝ) < cyclicConstant p := by
  have htpow : (731739481/1000000000 : ℝ) ^ (75/16 : ℝ) ≤ (2312975526825407/10000000000000000 : ℝ) := by
    have hpowers : (731739481/1000000000 : ℝ)^75 ≤ (2312975526825407/10000000000000000 : ℝ)^16 := by
      have hnat : (731739481 : ℕ)^75*10000000000000000^16 ≤ 2312975526825407^16*1000000000^75 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        731739481 1000000000 2312975526825407 10000000000000000 75 16 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (731739481/1000000000 : ℝ)) (X := (2312975526825407/10000000000000000 : ℝ)) (by norm_num) (by norm_num) 75 16 (by norm_num) hpowers
    exact h
  have hAU : (22312975526825407/10000000000000000 : ℝ) ≤ (2966872886455519/2500000000000000 : ℝ) ^ (75/16 : ℝ) := by
    have hpowers : (22312975526825407/10000000000000000 : ℝ)^16 ≤ (2966872886455519/2500000000000000 : ℝ)^75 := by
      have hnat : (22312975526825407 : ℕ)^16*2500000000000000^75 ≤ 2966872886455519^75*10000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        22312975526825407 10000000000000000 2966872886455519 2500000000000000 16 75 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2966872886455519/2500000000000000 : ℝ)) (X := (22312975526825407/10000000000000000 : ℝ)) (by norm_num) 75 16 (by norm_num) hpowers
    exact h
  have hCU : (3 : ℝ) ^ (16/75 : ℝ) ≤ (3160282282318219/2500000000000000 : ℝ) := by
    have hpowers : (3 : ℝ)^16 ≤ (3160282282318219/2500000000000000 : ℝ)^75 := by
      have hnat : (3 : ℕ)^16*2500000000000000^75 ≤ 3160282282318219^75*1^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        3 1 3160282282318219 2500000000000000 16 75 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (3 : ℝ)) (X := (3160282282318219/2500000000000000 : ℝ)) (by norm_num) (by norm_num) 16 75 (by norm_num) hpowers
    exact h
  have hA : cyclicA p (731739481/1000000000 : ℝ) ≤ (2966872886455519/2500000000000000 : ℝ) := by
    apply cyclicA_cap_from_power (a := (75/16 : ℝ)) (by linarith only [hpa]) (by norm_num) hpa
      (by norm_num) (by norm_num) (by norm_num)
    have h : (731739481/1000000000 : ℝ)^(75/16 : ℝ)+2 ≤ (2312975526825407/10000000000000000 : ℝ)+2 := add_le_add htpow (le_refl (2:ℝ))
    rw [show (2312975526825407/10000000000000000 : ℝ)+2=(22312975526825407/10000000000000000 : ℝ) by norm_num] at h
    exact h.trans hAU
  have hC : (3 : ℝ)^(1/p) ≤ (3160282282318219/2500000000000000 : ℝ) := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
      (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < (75/16 : ℝ)) hpa)
    rw [show (1:ℝ)/(75/16 : ℝ)=(16/75 : ℝ) by norm_num] at h
    exact h.trans hCU
  have hB : (2500086189471299543/1250000000000000000 : ℝ) ≤ cyclicB p (731739481/1000000000 : ℝ) := by
    have h := lower_support_w4864 p hpa hpb ![2,1-(731739481/1000000000 : ℝ),1-(731739481/1000000000 : ℝ)]
    change (4999363897/5000000000 : ℝ)*2+(1506897/2500000000 : ℝ)*(1-(731739481/1000000000 : ℝ))+(1506897/2500000000 : ℝ)*(1-(731739481/1000000000 : ℝ)) ≤ lpNorm p ![2,1-(731739481/1000000000 : ℝ),1-(731739481/1000000000 : ℝ)] at h
    rw [cyclicB_eq_norm]
    norm_num at h ⊢
    linarith only [h]
  exact cyclicConstant_lower_from_bounds (by linarith only [hpa]) (by norm_num) (by norm_num)
    hA hC hB (by norm_num)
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
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 40000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4

theorem box_nonnegative_w1621 (p : ℝ) (hpa : (4799/1024 : ℝ) ≤ p) (hpb : p ≤ (4803/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ)
    (hbox : ∀ j i, if j=i then -(16239/25000 : ℝ) ≤ X j i ∧ X j i ≤ -(58313/100000 : ℝ)
      else (80651/100000 : ℝ) ≤ X j i ∧ X j i ≤ (2748/3125 : ℝ)) :
    0 ≤ tripleDeficit p (cyclicConstant p) X := by
  have hKlo := scalar_lower_w1621 p hpa hpb
  have hKhi := scalar_upper_w1621 p hpa hpb
  have hKone := one_le_cyclicConstant (by linarith : (1 : ℝ) < p)
  have hdiagpow : (649560/1044667 : ℝ) ^ (4799/1024 : ℝ) ≤ (10786873140341739673/100000000000000000000 : ℝ) := by
    have hpowers : (649560/1044667 : ℝ)^4799 ≤ (10786873140341739673/100000000000000000000 : ℝ)^1024 := by
      have hnat : (649560 : ℕ)^4799*100000000000000000000^1024 ≤ 10786873140341739673^1024*1044667^4799 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        649560 1044667 10786873140341739673 100000000000000000000 4799 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (649560/1044667 : ℝ)) (X := (10786873140341739673/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 4799 1024 (by norm_num) hpowers
    exact h
  have hoffpow : (879360/1044667 : ℝ) ^ (4799/1024 : ℝ) ≤ (5575781091809843353/12500000000000000000 : ℝ) := by
    have hpowers : (879360/1044667 : ℝ)^4799 ≤ (5575781091809843353/12500000000000000000 : ℝ)^1024 := by
      have hnat : (879360 : ℕ)^4799*12500000000000000000^1024 ≤ 5575781091809843353^1024*1044667^4799 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        879360 1044667 5575781091809843353 12500000000000000000 4799 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (879360/1044667 : ℝ)) (X := (5575781091809843353/12500000000000000000 : ℝ)) (by norm_num) (by norm_num) 4799 1024 (by norm_num) hpowers
    exact h
  have htotalpow : (1175590/1486153 : ℝ) ^ (4799/1024 : ℝ) ≤ (16666565612804491329/50000000000000000000 : ℝ) := by
    have hpowers : (1175590/1486153 : ℝ)^4799 ≤ (16666565612804491329/50000000000000000000 : ℝ)^1024 := by
      have hnat : (1175590 : ℕ)^4799*50000000000000000000^1024 ≤ 16666565612804491329^1024*1486153^4799 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        1175590 1486153 16666565612804491329 50000000000000000000 4799 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (1175590/1486153 : ℝ)) (X := (16666565612804491329/50000000000000000000 : ℝ)) (by norm_num) (by norm_num) 4799 1024 (by norm_num) hpowers
    exact h
  have htailT : (44024310319/155408024920 : ℝ) ^ (2751/1024 : ℝ) ≤ (3375777602227670993/100000000000000000000 : ℝ) := by
    have hpowers : (44024310319/155408024920 : ℝ)^2751 ≤ (3375777602227670993/100000000000000000000 : ℝ)^1024 := by
      have hnat : (44024310319 : ℕ)^2751*100000000000000000000^1024 ≤ 3375777602227670993^1024*155408024920^2751 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        44024310319 155408024920 3375777602227670993 100000000000000000000 2751 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (44024310319/155408024920 : ℝ)) (X := (3375777602227670993/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 2751 1024 (by norm_num) hpowers
    exact h
  have htailC : (30946170541/94060035260 : ℝ) ^ (2751/1024 : ℝ) ≤ (126151165687001869/2500000000000000000 : ℝ) := by
    have hpowers : (30946170541/94060035260 : ℝ)^2751 ≤ (126151165687001869/2500000000000000000 : ℝ)^1024 := by
      have hnat : (30946170541 : ℕ)^2751*2500000000000000000^1024 ≤ 126151165687001869^1024*94060035260^2751 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        30946170541 94060035260 126151165687001869 2500000000000000000 2751 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (30946170541/94060035260 : ℝ)) (X := (126151165687001869/2500000000000000000 : ℝ)) (by norm_num) (by norm_num) 2751 1024 (by norm_num) hpowers
    exact h
  have hrows := rows_norm_cap_real (a := (4799/1024 : ℝ)) (U := (1044667/1000000 : ℝ))
    (by linarith only [hpa] : (0 : ℝ) < p) (by norm_num) hpa
    (by norm_num : (0 : ℝ) ≤ (58313/100000 : ℝ)) (by norm_num : (0 : ℝ) ≤ (16239/25000 : ℝ))
    (by norm_num : (0 : ℝ) ≤ (80651/100000 : ℝ)) (by norm_num : (0 : ℝ) ≤ (2748/3125 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
    (by
      rw [show (16239/25000 : ℝ)/(1044667/1000000 : ℝ)=(649560/1044667 : ℝ) by norm_num, show (2748/3125 : ℝ)/(1044667/1000000 : ℝ)=(879360/1044667 : ℝ) by norm_num]
      exact sum_two_bounds hdiagpow hoffpow (by norm_num)) X hbox
  have hcoord (i : Fin 3) : |(X 0+X 1+X 2) i| ≤ (117559/100000 : ℝ) := by
    have h00 := hbox 0 0; have h01 := hbox 0 1; have h02 := hbox 0 2
    have h10 := hbox 1 0; have h11 := hbox 1 1; have h12 := hbox 1 2
    have h20 := hbox 2 0; have h21 := hbox 2 1; have h22 := hbox 2 2
    norm_num [Fin.ext_iff] at h00 h01 h02 h10 h11 h12 h20 h21 h22
    fin_cases i
    · change |X 0 0+X 1 0+X 2 0| ≤ (117559/100000 : ℝ)
      apply abs_le.mpr
      constructor <;> linarith only [h00,h10,h20]
    · change |X 0 1+X 1 1+X 2 1| ≤ (117559/100000 : ℝ)
      apply abs_le.mpr
      constructor <;> linarith only [h01,h11,h21]
    · change |X 0 2+X 1 2+X 2 2| ≤ (117559/100000 : ℝ)
      apply abs_le.mpr
      constructor <;> linarith only [h02,h12,h22]
  have htotal : lpNorm p (X 0+X 1+X 2) ≤ (1486153/1000000 : ℝ) := by
    apply HlawkaSchatten.DiagonalCutoff12.norm_cap_of_power_budget (by linarith only [hpa] : (0 : ℝ) < p)
      (a := (4799/1024 : ℝ)) (by norm_num) hpa (by norm_num : (0 : ℝ) ≤ (1486153/1000000 : ℝ))
      (fun _ : Fin 3 => (1175590/1486153 : ℝ)) (X 0+X 1+X 2)
    · intro i; norm_num
    · intro i; norm_num
    · intro i; norm_num; exact hcoord i
    · simpa only [Fin.sum_univ_three] using three_bounds htotalpow (by norm_num)
  have hpairs : ∀ i j l : Fin 3, i ≠ j → i ≠ l → j ≠ l → (80651/50000 : ℝ) ≤ X j i+X l i := by
    intro i j l hij hil hjl
    have hj := hbox j i; have hl := hbox l i
    simp only [if_neg hij.symm] at hj
    simp only [if_neg hil.symm] at hl
    linarith only [hj.1,hl.1]
  have hoff : (241953/50000 : ℝ) ≤ X 0 1+X 0 2+X 1 0+X 1 2+X 2 0+X 2 1 := by
    have h01 := hbox 0 1; have h02 := hbox 0 2
    have h10 := hbox 1 0; have h12 := hbox 1 2
    have h20 := hbox 2 0; have h21 := hbox 2 1
    norm_num [Fin.ext_iff] at h01 h02 h10 h12 h20 h21
    linarith only [h01.1,h02.1,h10.1,h12.1,h20.1,h21.1]
  have hrT : (44024310319/155408024920 : ℝ)^(p-2) ≤ (3375777602227670993/100000000000000000000 : ℝ) := by
    have h := Real.rpow_le_rpow_of_exponent_ge' (by norm_num : (0 : ℝ) ≤ (44024310319/155408024920 : ℝ))
      (by norm_num) (by norm_num : (0 : ℝ) ≤ (2751/1024 : ℝ)) (by linarith only [hpa] : (2751/1024 : ℝ) ≤ p-2)
    exact h.trans htailT
  have hrC : (30946170541/94060035260 : ℝ)^(p-2) ≤ (126151165687001869/2500000000000000000 : ℝ) := by
    have h := Real.rpow_le_rpow_of_exponent_ge' (by norm_num : (0 : ℝ) ≤ (30946170541/94060035260 : ℝ))
      (by norm_num) (by norm_num : (0 : ℝ) ≤ (2751/1024 : ℝ)) (by linarith only [hpa] : (2751/1024 : ℝ) ≤ p-2)
    exact h.trans htailC
  have hNT : (19831103544950239428067985684642254535729901/957671327259541112208003936930370333984375 : ℝ)*(44024310319/155408024920 : ℝ)^(p-2) ≤ 1 := by
    nlinarith only [hrT]
  have hNC : (372775825768208423329397814088697709179650088661159297369/10795933677487364478972428063988758544142072396876000000 : ℝ)*(30946170541/94060035260 : ℝ)^(p-2) ≤ (1558107/625000 : ℝ) := by
    nlinarith only [hrC]
  apply nonnegative_of_split_curvature_margins
    (p := p) (Klo := (2183107/1250000 : ℝ)) (Khi := (89/50 : ℝ)) (ell := (58313/100000 : ℝ)) (u := (16239/25000 : ℝ)) (v := (80651/100000 : ℝ)) (w := (2748/3125 : ℝ)) (U := (1044667/1000000 : ℝ)) (A := (1486153/1000000 : ℝ)) (J := (80651/50000 : ℝ)) (W0 := (241953/50000 : ℝ)) (m := (58313/100000 : ℝ)) (M := (2748/3125 : ℝ)) (r := (14625619213/21390500000 : ℝ)) (R := (3242876613/4214675000 : ℝ)) (L := (80651/50000 : ℝ)) (s := (48173/50000 : ℝ)) (t := (117559/100000 : ℝ)) (eta := (29623/100000 : ℝ)) (eps1 := (2231/1000 : ℝ)) (eps2 := (66/125 : ℝ)) (gT := (1199453289912994466548406065841029224/94994118089996762565424253827515625 : ℝ)) (gC := (116272726434830313881673541931449448239420722360327/3881936698207506043200957382495864871856766804000 : ℝ))
    (by linarith only [hpa]) (by linarith only [hKone]) hKlo.le hKhi
  all_goals first
    | exact hbox
    | exact hrows
    | exact htotal
    | exact hpairs
    | exact hoff
    | (norm_num at hNT ⊢; exact hNT)
    | (norm_num at hNC ⊢; exact hNC)
    | norm_num

end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4
theorem positive_nonnegative_w1621 (p A d : ℝ) (hA : A ≤ 3)
    (hpa : (4799/1024 : ℝ) ≤ p) (hpb : p ≤ (4803/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (2183107/1250000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2/5 : ℝ)*pair X i i) :
    0 ≤ tripleDeficit p (cyclicConstant p) X := by
  have hlower : ∀ i h, i ≠ h → (0:ℝ)*pair X i i ≤ pair X i h := by simpa using hsign
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have h0 := rectangle_block_w1621_b0 p A d hA hpa hpb X hX hsign hratio hlower
  have h1 := rectangle_block_w1621_b1 p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h0 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h0 i h hih).1; nlinarith only [hh,hmain i])
  have h2 := rectangle_block_w1621_b2 p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h1 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h1 i h hih).1; nlinarith only [hh,hmain i])
  exact box_nonnegative_w1621 p hpa hpb X h2
end HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4
theorem real_three_w1621_s0 (p : ℝ) (hpa : (4799/1024 : ℝ) ≤ p) (hpb : p ≤ (75/16 : ℝ)) :
    HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by
  intro x y z
  by_contra hf
  have hneg : hlawkaDeficit p (cyclicConstant p) x y z < 0 := by
    rw [HlawkaSchatten.DiagonalConstruction.hlawkaDeficit_eq]
    exact sub_neg.mpr (lt_of_not_ge hf)
  have hlower := scalar_lower_w1621 p (by linarith only [hpa]) (by linarith only [hpb])
  have he := coarse_scalar_repeated_p005 p (by linarith only [hpa])
  have henv : scalarEnvelope p (29289/50000 : ℝ) < cyclicConstant p := by
    have hcap : (170069/462500 : ℝ)*p ≤ (2183107/1250000 : ℝ) := by linarith only [hpb]
    exact (he.1.trans_le hcap).trans hlower
  have hc := coarse_repeated_p005 p (by linarith only [hpa]) (by linarith only [hpb])
  have hs := coarse_distinct_p014 p (by linarith only [hpa]) (by linarith only [hpb])
  obtain ⟨X,hX,hsign,hratio,hfX⟩ := normalized_positive_of_localizations
    (p := p) (q := (29289/50000 : ℝ)) (k := (2183107/1250000 : ℝ)) (d0 := (15771/20000 : ℝ))
    (kc := (172069/100000 : ℝ)) (Ac := (87867/50000 : ℝ)) (dc := (15771/20000 : ℝ))
    (ks := (172069/100000 : ℝ)) (As := (87867/50000 : ℝ)) (ds := (15771/20000 : ℝ))
    (by linarith only [hpa]) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) he.2
    hc hs.1 hs.2 hlower henv x y z hneg
  have hframe : Frame p (2183107/1250000 : ℝ) (3*(29289/50000 : ℝ)) (15771/20000 : ℝ) X :=
    frame_weaken (by linarith only [hpa]) hX (by norm_num) le_rfl le_rfl
  have hh := positive_nonnegative_w1621 p (3*(29289/50000 : ℝ)) (15771/20000 : ℝ)
    (by norm_num) (by linarith only [hpa]) (by linarith only [hpb]) X hframe hsign hratio
  exact (not_lt_of_ge hh) hfX

theorem real_three_w1621_s1 (p : ℝ) (hpa : (75/16 : ℝ) ≤ p) (hpb : p ≤ (4803/1024 : ℝ)) :
    HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by
  intro x y z
  by_contra hf
  have hneg : hlawkaDeficit p (cyclicConstant p) x y z < 0 := by
    rw [HlawkaSchatten.DiagonalConstruction.hlawkaDeficit_eq]
    exact sub_neg.mpr (lt_of_not_ge hf)
  have hlower := scalar_lower_w4864 p (by linarith only [hpa]) (by linarith only [hpb])
  have he := coarse_scalar_distinct_p015 p (by linarith only [hpa])
  have henv : scalarEnvelope p (11637/20000 : ℝ) < cyclicConstant p := by
    have hcap : (57553/156250 : ℝ)*p ≤ (174659/100000 : ℝ) := by linarith only [hpb]
    exact (he.1.trans_le hcap).trans hlower
  have hc := coarse_repeated_p005 p (by linarith only [hpa]) (by linarith only [hpb])
  have hs := coarse_distinct_p015 p (by linarith only [hpa]) (by linarith only [hpb])
  obtain ⟨X,hX,hsign,hratio,hfX⟩ := normalized_positive_of_localizations
    (p := p) (q := (11637/20000 : ℝ)) (k := (174659/100000 : ℝ)) (d0 := (15821/20000 : ℝ))
    (kc := (172069/100000 : ℝ)) (Ac := (87867/50000 : ℝ)) (dc := (15771/20000 : ℝ))
    (ks := (174659/100000 : ℝ)) (As := (34911/20000 : ℝ)) (ds := (15821/20000 : ℝ))
    (by linarith only [hpa]) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) he.2
    hc hs.1 hs.2 hlower henv x y z hneg
  have hframe : Frame p (2183107/1250000 : ℝ) (3*(11637/20000 : ℝ)) (15821/20000 : ℝ) X :=
    frame_weaken (by linarith only [hpa]) hX (by norm_num) le_rfl le_rfl
  have hh := positive_nonnegative_w1621 p (3*(11637/20000 : ℝ)) (15821/20000 : ℝ)
    (by norm_num) (by linarith only [hpa]) (by linarith only [hpb]) X hframe hsign hratio
  exact (not_lt_of_ge hh) hfX

theorem real_three_w1621 (p : ℝ) (hpa : (4799/1024 : ℝ) ≤ p) (hpb : p ≤ (4803/1024 : ℝ)) :
    HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by
  by_cases hcut0 : p ≤ (75/16 : ℝ)
  · exact real_three_w1621_s0 p (by linarith only [hpa]) hcut0
  exact real_three_w1621_s1 p (by linarith only [hpa,hcut0]) hpb

end HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4

theorem solution (p : ℝ) (hpa : (4799/1024 : ℝ) ≤ p) (hpb : p ≤ (4803/1024 : ℝ)) :
    HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by
  exact HlawkaSchatten.DiagonalCutoff4.real_three_w1621 p hpa hpb

#print axioms solution
