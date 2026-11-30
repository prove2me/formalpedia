-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.wide_coarse_distinct_p020_b019
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-29T01:38:42.449465+00:00
-- url     : https://prove2.me/submissions/fe653491-11f1-4d14-91a2-5e78ed2e3cbe

import Definitions.hex_57.hex_e9.Def_HlawkaSchatten_DiagonalCutoff4_FiniteCharts
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
import Theorems.hex_52.hex_67.Thm_HlawkaSchatten_DiagonalCutoff4_ordered_majorant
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
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 40000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle HlawkaSchatten.DiagonalCutoff6
theorem collision_support_c320037_s0_0 (p : ℝ) (hpa : (5 : ℝ) ≤ p) (hpb : p ≤ (41/8 : ℝ)) (x : Fin 3 → ℝ) :
    (-417371291/5000000000 : ℝ)*x 0 + (-1734458901/2500000000 : ℝ)*x 1 + (3990098249/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (417371291/5000000000 : ℝ)^41 ≤ (2286023923791/50000000000000 : ℝ)^33 := by
    have hnat : (417371291 : ℕ)^41*50000000000000^33 ≤ 2286023923791^33*5000000000^41 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      417371291 5000000000 2286023923791 50000000000000 41 33 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1734458901/2500000000 : ℝ)^41 ≤ (7936753047511/12500000000000 : ℝ)^33 := by
    have hnat : (1734458901 : ℕ)^41*12500000000000^33 ≤ 7936753047511^33*2500000000^41 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1734458901 2500000000 7936753047511 12500000000000 41 33 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3990098249/10000000000 : ℝ)^41 ≤ (31933927760833/100000000000000 : ℝ)^33 := by
    have hnat : (3990098249 : ℕ)^41*100000000000000^33 ≤ 31933927760833^33*10000000000^41 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3990098249 10000000000 31933927760833 100000000000000 41 33 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (41/8 : ℝ)) 41 33 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-417371291/5000000000 : ℝ), (-1734458901/2500000000 : ℝ), (3990098249/10000000000 : ℝ)] ![(2286023923791/50000000000000 : ℝ), (7936753047511/12500000000000 : ℝ), (31933927760833/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-417371291/5000000000 : ℝ)|^41 ≤ (2286023923791/50000000000000 : ℝ)^33
        have hw : |(-417371291/5000000000 : ℝ)|=(417371291/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1734458901/2500000000 : ℝ)|^41 ≤ (7936753047511/12500000000000 : ℝ)^33
        have hw : |(-1734458901/2500000000 : ℝ)|=(1734458901/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(3990098249/10000000000 : ℝ)|^41 ≤ (31933927760833/100000000000000 : ℝ)^33
        have hw : |(3990098249/10000000000 : ℝ)|=(3990098249/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c320037_s0_1 (p : ℝ) (hpa : (5 : ℝ) ≤ p) (hpb : p ≤ (41/8 : ℝ)) (x : Fin 3 → ℝ) :
    (4931656887/10000000000 : ℝ)*x 0 + (3104198529/10000000000 : ℝ)*x 1 + (860585997/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4931656887/10000000000 : ℝ)^41 ≤ (20774801506489/50000000000000 : ℝ)^33 := by
    have hnat : (4931656887 : ℕ)^41*50000000000000^33 ≤ 20774801506489^33*10000000000^41 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4931656887 10000000000 20774801506489 50000000000000 41 33 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3104198529/10000000000 : ℝ)^41 ≤ (5844208978689/25000000000000 : ℝ)^33 := by
    have hnat : (3104198529 : ℕ)^41*25000000000000^33 ≤ 5844208978689^33*10000000000^41 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3104198529 10000000000 5844208978689 25000000000000 41 33 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (860585997/2000000000 : ℝ)^41 ≤ (17536780525783/50000000000000 : ℝ)^33 := by
    have hnat : (860585997 : ℕ)^41*50000000000000^33 ≤ 17536780525783^33*2000000000^41 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      860585997 2000000000 17536780525783 50000000000000 41 33 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (41/8 : ℝ)) 41 33 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4931656887/10000000000 : ℝ), (3104198529/10000000000 : ℝ), (860585997/2000000000 : ℝ)] ![(20774801506489/50000000000000 : ℝ), (5844208978689/25000000000000 : ℝ), (17536780525783/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4931656887/10000000000 : ℝ)|^41 ≤ (20774801506489/50000000000000 : ℝ)^33
        have hw : |(4931656887/10000000000 : ℝ)|=(4931656887/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3104198529/10000000000 : ℝ)|^41 ≤ (5844208978689/25000000000000 : ℝ)^33
        have hw : |(3104198529/10000000000 : ℝ)|=(3104198529/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(860585997/2000000000 : ℝ)|^41 ≤ (17536780525783/50000000000000 : ℝ)^33
        have hw : |(860585997/2000000000 : ℝ)|=(860585997/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c320037_s0_2 (p : ℝ) (hpa : (5 : ℝ) ≤ p) (hpb : p ≤ (41/8 : ℝ)) (x : Fin 3 → ℝ) :
    (2465829211/5000000000 : ℝ)*x 0 + (-3012168837/10000000000 : ℝ)*x 1 + (-2193722851/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2465829211/5000000000 : ℝ)^41 ≤ (41549619080627/100000000000000 : ℝ)^33 := by
    have hnat : (2465829211 : ℕ)^41*100000000000000^33 ≤ 41549619080627^33*5000000000^41 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2465829211 5000000000 41549619080627 100000000000000 41 33 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3012168837/10000000000 : ℝ)^41 ≤ (22518892252027/100000000000000 : ℝ)^33 := by
    have hnat : (3012168837 : ℕ)^41*100000000000000^33 ≤ 22518892252027^33*10000000000^41 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3012168837 10000000000 22518892252027 100000000000000 41 33 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2193722851/5000000000 : ℝ)^41 ≤ (35931488648769/100000000000000 : ℝ)^33 := by
    have hnat : (2193722851 : ℕ)^41*100000000000000^33 ≤ 35931488648769^33*5000000000^41 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2193722851 5000000000 35931488648769 100000000000000 41 33 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (41/8 : ℝ)) 41 33 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2465829211/5000000000 : ℝ), (-3012168837/10000000000 : ℝ), (-2193722851/5000000000 : ℝ)] ![(41549619080627/100000000000000 : ℝ), (22518892252027/100000000000000 : ℝ), (35931488648769/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2465829211/5000000000 : ℝ)|^41 ≤ (41549619080627/100000000000000 : ℝ)^33
        have hw : |(2465829211/5000000000 : ℝ)|=(2465829211/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-3012168837/10000000000 : ℝ)|^41 ≤ (22518892252027/100000000000000 : ℝ)^33
        have hw : |(-3012168837/10000000000 : ℝ)|=(3012168837/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2193722851/5000000000 : ℝ)|^41 ≤ (35931488648769/100000000000000 : ℝ)^33
        have hw : |(-2193722851/5000000000 : ℝ)|=(2193722851/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c320037_s0_6 (p : ℝ) (hpa : (5 : ℝ) ≤ p) (hpb : p ≤ (41/8 : ℝ)) (x : Fin 3 → ℝ) :
    (3948044067/5000000000 : ℝ)*x 0 + (-1366426069/10000000000 : ℝ)*x 1 + (37533713/156250000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (3948044067/5000000000 : ℝ)^41 ≤ (37283113262183/50000000000000 : ℝ)^33 := by
    have hnat : (3948044067 : ℕ)^41*50000000000000^33 ≤ 37283113262183^33*5000000000^41 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3948044067 5000000000 37283113262183 50000000000000 41 33 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1366426069/10000000000 : ℝ)^41 ≤ (1054244336471/12500000000000 : ℝ)^33 := by
    have hnat : (1366426069 : ℕ)^41*12500000000000^33 ≤ 1054244336471^33*10000000000^41 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1366426069 10000000000 1054244336471 12500000000000 41 33 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (37533713/156250000 : ℝ)^41 ≤ (16999818765761/100000000000000 : ℝ)^33 := by
    have hnat : (37533713 : ℕ)^41*100000000000000^33 ≤ 16999818765761^33*156250000^41 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      37533713 156250000 16999818765761 100000000000000 41 33 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (41/8 : ℝ)) 41 33 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(3948044067/5000000000 : ℝ), (-1366426069/10000000000 : ℝ), (37533713/156250000 : ℝ)] ![(37283113262183/50000000000000 : ℝ), (1054244336471/12500000000000 : ℝ), (16999818765761/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(3948044067/5000000000 : ℝ)|^41 ≤ (37283113262183/50000000000000 : ℝ)^33
        have hw : |(3948044067/5000000000 : ℝ)|=(3948044067/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1366426069/10000000000 : ℝ)|^41 ≤ (1054244336471/12500000000000 : ℝ)^33
        have hw : |(-1366426069/10000000000 : ℝ)|=(1366426069/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(37533713/156250000 : ℝ)|^41 ≤ (16999818765761/100000000000000 : ℝ)^33
        have hw : |(37533713/156250000 : ℝ)|=(37533713/156250000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c320037_s0_7 (p : ℝ) (hpa : (5 : ℝ) ≤ p) (hpb : p ≤ (41/8 : ℝ)) (x : Fin 3 → ℝ) :
    (-670102713/10000000000 : ℝ)*x 0 + (-4103162163/5000000000 : ℝ)*x 1 + (1274298481/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (670102713/10000000000 : ℝ)^41 ≤ (1739961316543/50000000000000 : ℝ)^33 := by
    have hnat : (670102713 : ℕ)^41*50000000000000^33 ≤ 1739961316543^33*10000000000^41 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      670102713 10000000000 1739961316543 50000000000000 41 33 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4103162163/5000000000 : ℝ)^41 ≤ (19555829566861/25000000000000 : ℝ)^33 := by
    have hnat : (4103162163 : ℕ)^41*25000000000000^33 ≤ 19555829566861^33*5000000000^41 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4103162163 5000000000 19555829566861 25000000000000 41 33 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1274298481/5000000000 : ℝ)^41 ≤ (9148379544693/50000000000000 : ℝ)^33 := by
    have hnat : (1274298481 : ℕ)^41*50000000000000^33 ≤ 9148379544693^33*5000000000^41 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1274298481 5000000000 9148379544693 50000000000000 41 33 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (41/8 : ℝ)) 41 33 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-670102713/10000000000 : ℝ), (-4103162163/5000000000 : ℝ), (1274298481/5000000000 : ℝ)] ![(1739961316543/50000000000000 : ℝ), (19555829566861/25000000000000 : ℝ), (9148379544693/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-670102713/10000000000 : ℝ)|^41 ≤ (1739961316543/50000000000000 : ℝ)^33
        have hw : |(-670102713/10000000000 : ℝ)|=(670102713/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-4103162163/5000000000 : ℝ)|^41 ≤ (19555829566861/25000000000000 : ℝ)^33
        have hw : |(-4103162163/5000000000 : ℝ)|=(4103162163/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1274298481/5000000000 : ℝ)|^41 ≤ (9148379544693/50000000000000 : ℝ)^33
        have hw : |(1274298481/5000000000 : ℝ)|=(1274298481/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c320037_s0_8 (p : ℝ) (hpa : (5 : ℝ) ≤ p) (hpb : p ≤ (41/8 : ℝ)) (x : Fin 3 → ℝ) :
    (477541813/1000000000 : ℝ)*x 0 + (720718461/2500000000 : ℝ)*x 1 + (2331449731/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (477541813/1000000000 : ℝ)^41 ≤ (3992050133479/10000000000000 : ℝ)^33 := by
    have hnat : (477541813 : ℕ)^41*10000000000000^33 ≤ 3992050133479^33*1000000000^41 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      477541813 1000000000 3992050133479 10000000000000 41 33 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (720718461/2500000000 : ℝ)^41 ≤ (10662137567449/50000000000000 : ℝ)^33 := by
    have hnat : (720718461 : ℕ)^41*50000000000000^33 ≤ 10662137567449^33*2500000000^41 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      720718461 2500000000 10662137567449 50000000000000 41 33 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2331449731/5000000000 : ℝ)^41 ≤ (38755223513979/100000000000000 : ℝ)^33 := by
    have hnat : (2331449731 : ℕ)^41*100000000000000^33 ≤ 38755223513979^33*5000000000^41 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2331449731 5000000000 38755223513979 100000000000000 41 33 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (41/8 : ℝ)) 41 33 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(477541813/1000000000 : ℝ), (720718461/2500000000 : ℝ), (2331449731/5000000000 : ℝ)] ![(3992050133479/10000000000000 : ℝ), (10662137567449/50000000000000 : ℝ), (38755223513979/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(477541813/1000000000 : ℝ)|^41 ≤ (3992050133479/10000000000000 : ℝ)^33
        have hw : |(477541813/1000000000 : ℝ)|=(477541813/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(720718461/2500000000 : ℝ)|^41 ≤ (10662137567449/50000000000000 : ℝ)^33
        have hw : |(720718461/2500000000 : ℝ)|=(720718461/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2331449731/5000000000 : ℝ)|^41 ≤ (38755223513979/100000000000000 : ℝ)^33
        have hw : |(2331449731/5000000000 : ℝ)|=(2331449731/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c320037_s0_9 (p : ℝ) (hpa : (5 : ℝ) ≤ p) (hpb : p ≤ (41/8 : ℝ)) (x : Fin 3 → ℝ) :
    (4775418263/10000000000 : ℝ)*x 0 + (-2417242643/10000000000 : ℝ)*x 1 + (-633089689/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4775418263/10000000000 : ℝ)^41 ≤ (9980125679037/25000000000000 : ℝ)^33 := by
    have hnat : (4775418263 : ℕ)^41*25000000000000^33 ≤ 9980125679037^33*10000000000^41 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4775418263 10000000000 9980125679037 25000000000000 41 33 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2417242643/10000000000 : ℝ)^41 ≤ (8566277312713/50000000000000 : ℝ)^33 := by
    have hnat : (2417242643 : ℕ)^41*50000000000000^33 ≤ 8566277312713^33*10000000000^41 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2417242643 10000000000 8566277312713 50000000000000 41 33 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (633089689/1250000000 : ℝ)^41 ≤ (21473471316699/50000000000000 : ℝ)^33 := by
    have hnat : (633089689 : ℕ)^41*50000000000000^33 ≤ 21473471316699^33*1250000000^41 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      633089689 1250000000 21473471316699 50000000000000 41 33 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (41/8 : ℝ)) 41 33 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4775418263/10000000000 : ℝ), (-2417242643/10000000000 : ℝ), (-633089689/1250000000 : ℝ)] ![(9980125679037/25000000000000 : ℝ), (8566277312713/50000000000000 : ℝ), (21473471316699/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4775418263/10000000000 : ℝ)|^41 ≤ (9980125679037/25000000000000 : ℝ)^33
        have hw : |(4775418263/10000000000 : ℝ)|=(4775418263/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2417242643/10000000000 : ℝ)|^41 ≤ (8566277312713/50000000000000 : ℝ)^33
        have hw : |(-2417242643/10000000000 : ℝ)|=(2417242643/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-633089689/1250000000 : ℝ)|^41 ≤ (21473471316699/50000000000000 : ℝ)^33
        have hw : |(-633089689/1250000000 : ℝ)|=(633089689/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c320037_s0_13 (p : ℝ) (hpa : (5 : ℝ) ≤ p) (hpb : p ≤ (41/8 : ℝ)) (x : Fin 3 → ℝ) :
    (297138653/400000000 : ℝ)*x 0 + (-85463653/2500000000 : ℝ)*x 1 + (373039099/1000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (297138653/400000000 : ℝ)^41 ≤ (69119722414829/100000000000000 : ℝ)^33 := by
    have hnat : (297138653 : ℕ)^41*100000000000000^33 ≤ 69119722414829^33*400000000^41 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      297138653 400000000 69119722414829 100000000000000 41 33 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (85463653/2500000000 : ℝ)^41 ≤ (301605364401/20000000000000 : ℝ)^33 := by
    have hnat : (85463653 : ℕ)^41*20000000000000^33 ≤ 301605364401^33*2500000000^41 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      85463653 2500000000 301605364401 20000000000000 41 33 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (373039099/1000000000 : ℝ)^41 ≤ (5874450149497/20000000000000 : ℝ)^33 := by
    have hnat : (373039099 : ℕ)^41*20000000000000^33 ≤ 5874450149497^33*1000000000^41 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      373039099 1000000000 5874450149497 20000000000000 41 33 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (41/8 : ℝ)) 41 33 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(297138653/400000000 : ℝ), (-85463653/2500000000 : ℝ), (373039099/1000000000 : ℝ)] ![(69119722414829/100000000000000 : ℝ), (301605364401/20000000000000 : ℝ), (5874450149497/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(297138653/400000000 : ℝ)|^41 ≤ (69119722414829/100000000000000 : ℝ)^33
        have hw : |(297138653/400000000 : ℝ)|=(297138653/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-85463653/2500000000 : ℝ)|^41 ≤ (301605364401/20000000000000 : ℝ)^33
        have hw : |(-85463653/2500000000 : ℝ)|=(85463653/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(373039099/1000000000 : ℝ)|^41 ≤ (5874450149497/20000000000000 : ℝ)^33
        have hw : |(373039099/1000000000 : ℝ)|=(373039099/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c320037_s0_14 (p : ℝ) (hpa : (5 : ℝ) ≤ p) (hpb : p ≤ (41/8 : ℝ)) (x : Fin 3 → ℝ) :
    (-27195323/2500000000 : ℝ)*x 0 + (-6722629767/10000000000 : ℝ)*x 1 + (37167497/80000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (27195323/2500000000 : ℝ)^41 ≤ (363552683871/100000000000000 : ℝ)^33 := by
    have hnat : (27195323 : ℕ)^41*100000000000000^33 ≤ 363552683871^33*2500000000^41 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      27195323 2500000000 363552683871 100000000000000 41 33 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (6722629767/10000000000 : ℝ)^41 ≤ (15264076102473/25000000000000 : ℝ)^33 := by
    have hnat : (6722629767 : ℕ)^41*25000000000000^33 ≤ 15264076102473^33*10000000000^41 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6722629767 10000000000 15264076102473 25000000000000 41 33 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (37167497/80000000 : ℝ)^41 ≤ (38580142890759/100000000000000 : ℝ)^33 := by
    have hnat : (37167497 : ℕ)^41*100000000000000^33 ≤ 38580142890759^33*80000000^41 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      37167497 80000000 38580142890759 100000000000000 41 33 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (41/8 : ℝ)) 41 33 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-27195323/2500000000 : ℝ), (-6722629767/10000000000 : ℝ), (37167497/80000000 : ℝ)] ![(363552683871/100000000000000 : ℝ), (15264076102473/25000000000000 : ℝ), (38580142890759/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-27195323/2500000000 : ℝ)|^41 ≤ (363552683871/100000000000000 : ℝ)^33
        have hw : |(-27195323/2500000000 : ℝ)|=(27195323/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-6722629767/10000000000 : ℝ)|^41 ≤ (15264076102473/25000000000000 : ℝ)^33
        have hw : |(-6722629767/10000000000 : ℝ)|=(6722629767/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(37167497/80000000 : ℝ)|^41 ≤ (38580142890759/100000000000000 : ℝ)^33
        have hw : |(37167497/80000000 : ℝ)|=(37167497/80000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c320037_s0_15 (p : ℝ) (hpa : (5 : ℝ) ≤ p) (hpb : p ≤ (41/8 : ℝ)) (x : Fin 3 → ℝ) :
    (2284988647/5000000000 : ℝ)*x 0 + (49228371/156250000 : ℝ)*x 1 + (462750549/1000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2284988647/5000000000 : ℝ)^41 ≤ (37798012265677/100000000000000 : ℝ)^33 := by
    have hnat : (2284988647 : ℕ)^41*100000000000000^33 ≤ 37798012265677^33*5000000000^41 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2284988647 5000000000 37798012265677 100000000000000 41 33 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (49228371/156250000 : ℝ)^41 ≤ (1190595776231/5000000000000 : ℝ)^33 := by
    have hnat : (49228371 : ℕ)^41*5000000000000^33 ≤ 1190595776231^33*156250000^41 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      49228371 156250000 1190595776231 5000000000000 41 33 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (462750549/1000000000 : ℝ)^41 ≤ (19195036094373/50000000000000 : ℝ)^33 := by
    have hnat : (462750549 : ℕ)^41*50000000000000^33 ≤ 19195036094373^33*1000000000^41 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      462750549 1000000000 19195036094373 50000000000000 41 33 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (41/8 : ℝ)) 41 33 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2284988647/5000000000 : ℝ), (49228371/156250000 : ℝ), (462750549/1000000000 : ℝ)] ![(37798012265677/100000000000000 : ℝ), (1190595776231/5000000000000 : ℝ), (19195036094373/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2284988647/5000000000 : ℝ)|^41 ≤ (37798012265677/100000000000000 : ℝ)^33
        have hw : |(2284988647/5000000000 : ℝ)|=(2284988647/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(49228371/156250000 : ℝ)|^41 ≤ (1190595776231/5000000000000 : ℝ)^33
        have hw : |(49228371/156250000 : ℝ)|=(49228371/156250000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(462750549/1000000000 : ℝ)|^41 ≤ (19195036094373/50000000000000 : ℝ)^33
        have hw : |(462750549/1000000000 : ℝ)|=(462750549/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c320037_s0_16 (p : ℝ) (hpa : (5 : ℝ) ≤ p) (hpb : p ≤ (41/8 : ℝ)) (x : Fin 3 → ℝ) :
    (2846537873/5000000000 : ℝ)*x 0 + (-653812531/2500000000 : ℝ)*x 1 + (-3940689661/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2846537873/5000000000 : ℝ)^41 ≤ (4966347848411/10000000000000 : ℝ)^33 := by
    have hnat : (2846537873 : ℕ)^41*10000000000000^33 ≤ 4966347848411^33*5000000000^41 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2846537873 5000000000 4966347848411 10000000000000 41 33 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (653812531/2500000000 : ℝ)^41 ≤ (590410862911/3125000000000 : ℝ)^33 := by
    have hnat : (653812531 : ℕ)^41*3125000000000^33 ≤ 590410862911^33*2500000000^41 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      653812531 2500000000 590410862911 3125000000000 41 33 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3940689661/10000000000 : ℝ)^41 ≤ (7860843470507/25000000000000 : ℝ)^33 := by
    have hnat : (3940689661 : ℕ)^41*25000000000000^33 ≤ 7860843470507^33*10000000000^41 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3940689661 10000000000 7860843470507 25000000000000 41 33 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (41/8 : ℝ)) 41 33 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2846537873/5000000000 : ℝ), (-653812531/2500000000 : ℝ), (-3940689661/10000000000 : ℝ)] ![(4966347848411/10000000000000 : ℝ), (590410862911/3125000000000 : ℝ), (7860843470507/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2846537873/5000000000 : ℝ)|^41 ≤ (4966347848411/10000000000000 : ℝ)^33
        have hw : |(2846537873/5000000000 : ℝ)|=(2846537873/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-653812531/2500000000 : ℝ)|^41 ≤ (590410862911/3125000000000 : ℝ)^33
        have hw : |(-653812531/2500000000 : ℝ)|=(653812531/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-3940689661/10000000000 : ℝ)|^41 ≤ (7860843470507/25000000000000 : ℝ)^33
        have hw : |(-3940689661/10000000000 : ℝ)|=(3940689661/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c320037_s0_20 (p : ℝ) (hpa : (5 : ℝ) ≤ p) (hpb : p ≤ (41/8 : ℝ)) (x : Fin 3 → ℝ) :
    (8975819579/10000000000 : ℝ)*x 0 + (-10076821/100000000 : ℝ)*x 1 + (1146990491/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (8975819579/10000000000 : ℝ)^41 ≤ (4371879129567/5000000000000 : ℝ)^33 := by
    have hnat : (8975819579 : ℕ)^41*5000000000000^33 ≤ 4371879129567^33*10000000000^41 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      8975819579 10000000000 4371879129567 5000000000000 41 33 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (10076821/100000000 : ℝ)^41 ≤ (5777035140081/100000000000000 : ℝ)^33 := by
    have hnat : (10076821 : ℕ)^41*100000000000000^33 ≤ 5777035140081^33*100000000^41 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      10076821 100000000 5777035140081 100000000000000 41 33 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1146990491/10000000000 : ℝ)^41 ≤ (1357076450837/20000000000000 : ℝ)^33 := by
    have hnat : (1146990491 : ℕ)^41*20000000000000^33 ≤ 1357076450837^33*10000000000^41 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1146990491 10000000000 1357076450837 20000000000000 41 33 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (41/8 : ℝ)) 41 33 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(8975819579/10000000000 : ℝ), (-10076821/100000000 : ℝ), (1146990491/10000000000 : ℝ)] ![(4371879129567/5000000000000 : ℝ), (5777035140081/100000000000000 : ℝ), (1357076450837/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(8975819579/10000000000 : ℝ)|^41 ≤ (4371879129567/5000000000000 : ℝ)^33
        have hw : |(8975819579/10000000000 : ℝ)|=(8975819579/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-10076821/100000000 : ℝ)|^41 ≤ (5777035140081/100000000000000 : ℝ)^33
        have hw : |(-10076821/100000000 : ℝ)|=(10076821/100000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1146990491/10000000000 : ℝ)|^41 ≤ (1357076450837/20000000000000 : ℝ)^33
        have hw : |(1146990491/10000000000 : ℝ)|=(1146990491/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c320037_s0_21 (p : ℝ) (hpa : (5 : ℝ) ≤ p) (hpb : p ≤ (41/8 : ℝ)) (x : Fin 3 → ℝ) :
    (-147347319/10000000000 : ℝ)*x 0 + (-954403259/1250000000 : ℝ)*x 1 + (3584511817/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (147347319/10000000000 : ℝ)^41 ≤ (265017161/50000000000 : ℝ)^33 := by
    have hnat : (147347319 : ℕ)^41*50000000000^33 ≤ 265017161^33*10000000000^41 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      147347319 10000000000 265017161 50000000000 41 33 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (954403259/1250000000 : ℝ)^41 ≤ (71517955168273/100000000000000 : ℝ)^33 := by
    have hnat : (954403259 : ℕ)^41*100000000000000^33 ≤ 71517955168273^33*1250000000^41 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      954403259 1250000000 71517955168273 100000000000000 41 33 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3584511817/10000000000 : ℝ)^41 ≤ (13976005249007/50000000000000 : ℝ)^33 := by
    have hnat : (3584511817 : ℕ)^41*50000000000000^33 ≤ 13976005249007^33*10000000000^41 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3584511817 10000000000 13976005249007 50000000000000 41 33 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (41/8 : ℝ)) 41 33 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-147347319/10000000000 : ℝ), (-954403259/1250000000 : ℝ), (3584511817/10000000000 : ℝ)] ![(265017161/50000000000 : ℝ), (71517955168273/100000000000000 : ℝ), (13976005249007/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-147347319/10000000000 : ℝ)|^41 ≤ (265017161/50000000000 : ℝ)^33
        have hw : |(-147347319/10000000000 : ℝ)|=(147347319/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-954403259/1250000000 : ℝ)|^41 ≤ (71517955168273/100000000000000 : ℝ)^33
        have hw : |(-954403259/1250000000 : ℝ)|=(954403259/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(3584511817/10000000000 : ℝ)|^41 ≤ (13976005249007/50000000000000 : ℝ)^33
        have hw : |(3584511817/10000000000 : ℝ)|=(3584511817/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c320037_s0_22 (p : ℝ) (hpa : (5 : ℝ) ≤ p) (hpb : p ≤ (41/8 : ℝ)) (x : Fin 3 → ℝ) :
    (353406883/625000000 : ℝ)*x 0 + (695034873/2500000000 : ℝ)*x 1 + (1226253/3200000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (353406883/625000000 : ℝ)^41 ≤ (24622918791623/50000000000000 : ℝ)^33 := by
    have hnat : (353406883 : ℕ)^41*50000000000000^33 ≤ 24622918791623^33*625000000^41 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      353406883 625000000 24622918791623 50000000000000 41 33 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (695034873/2500000000 : ℝ)^41 ≤ (20384255323737/100000000000000 : ℝ)^33 := by
    have hnat : (695034873 : ℕ)^41*100000000000000^33 ≤ 20384255323737^33*2500000000^41 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      695034873 2500000000 20384255323737 100000000000000 41 33 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1226253/3200000 : ℝ)^41 ≤ (3036990708649/10000000000000 : ℝ)^33 := by
    have hnat : (1226253 : ℕ)^41*10000000000000^33 ≤ 3036990708649^33*3200000^41 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1226253 3200000 3036990708649 10000000000000 41 33 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (41/8 : ℝ)) 41 33 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(353406883/625000000 : ℝ), (695034873/2500000000 : ℝ), (1226253/3200000 : ℝ)] ![(24622918791623/50000000000000 : ℝ), (20384255323737/100000000000000 : ℝ), (3036990708649/10000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(353406883/625000000 : ℝ)|^41 ≤ (24622918791623/50000000000000 : ℝ)^33
        have hw : |(353406883/625000000 : ℝ)|=(353406883/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(695034873/2500000000 : ℝ)|^41 ≤ (20384255323737/100000000000000 : ℝ)^33
        have hw : |(695034873/2500000000 : ℝ)|=(695034873/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1226253/3200000 : ℝ)|^41 ≤ (3036990708649/10000000000000 : ℝ)^33
        have hw : |(1226253/3200000 : ℝ)|=(1226253/3200000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c320037_s0_23 (p : ℝ) (hpa : (5 : ℝ) ≤ p) (hpb : p ≤ (41/8 : ℝ)) (x : Fin 3 → ℝ) :
    (570347581/1250000000 : ℝ)*x 0 + (-3081304281/10000000000 : ℝ)*x 1 + (-2348762849/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (570347581/1250000000 : ℝ)^41 ≤ (9431018381767/25000000000000 : ℝ)^33 := by
    have hnat : (570347581 : ℕ)^41*25000000000000^33 ≤ 9431018381767^33*1250000000^41 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      570347581 1250000000 9431018381767 25000000000000 41 33 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3081304281/10000000000 : ℝ)^41 ≤ (23162821318813/100000000000000 : ℝ)^33 := by
    have hnat : (3081304281 : ℕ)^41*100000000000000^33 ≤ 23162821318813^33*10000000000^41 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3081304281 10000000000 23162821318813 100000000000000 41 33 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2348762849/5000000000 : ℝ)^41 ≤ (3911310514057/10000000000000 : ℝ)^33 := by
    have hnat : (2348762849 : ℕ)^41*10000000000000^33 ≤ 3911310514057^33*5000000000^41 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2348762849 5000000000 3911310514057 10000000000000 41 33 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (41/8 : ℝ)) 41 33 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(570347581/1250000000 : ℝ), (-3081304281/10000000000 : ℝ), (-2348762849/5000000000 : ℝ)] ![(9431018381767/25000000000000 : ℝ), (23162821318813/100000000000000 : ℝ), (3911310514057/10000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(570347581/1250000000 : ℝ)|^41 ≤ (9431018381767/25000000000000 : ℝ)^33
        have hw : |(570347581/1250000000 : ℝ)|=(570347581/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-3081304281/10000000000 : ℝ)|^41 ≤ (23162821318813/100000000000000 : ℝ)^33
        have hw : |(-3081304281/10000000000 : ℝ)|=(3081304281/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2348762849/5000000000 : ℝ)|^41 ≤ (3911310514057/10000000000000 : ℝ)^33
        have hw : |(-2348762849/5000000000 : ℝ)|=(2348762849/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c320037_s0_27 (p : ℝ) (hpa : (5 : ℝ) ≤ p) (hpb : p ≤ (41/8 : ℝ)) (x : Fin 3 → ℝ) :
    (8995636859/10000000000 : ℝ)*x 0 + (-46096297/1250000000 : ℝ)*x 1 + (1650615829/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (8995636859/10000000000 : ℝ)^41 ≤ (87677495786717/100000000000000 : ℝ)^33 := by
    have hnat : (8995636859 : ℕ)^41*100000000000000^33 ≤ 87677495786717^33*10000000000^41 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      8995636859 10000000000 87677495786717 100000000000000 41 33 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (46096297/1250000000 : ℝ)^41 ≤ (207115668313/12500000000000 : ℝ)^33 := by
    have hnat : (46096297 : ℕ)^41*12500000000000^33 ≤ 207115668313^33*1250000000^41 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      46096297 1250000000 207115668313 12500000000000 41 33 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1650615829/10000000000 : ℝ)^41 ≤ (1066557885969/10000000000000 : ℝ)^33 := by
    have hnat : (1650615829 : ℕ)^41*10000000000000^33 ≤ 1066557885969^33*10000000000^41 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1650615829 10000000000 1066557885969 10000000000000 41 33 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (41/8 : ℝ)) 41 33 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(8995636859/10000000000 : ℝ), (-46096297/1250000000 : ℝ), (1650615829/10000000000 : ℝ)] ![(87677495786717/100000000000000 : ℝ), (207115668313/12500000000000 : ℝ), (1066557885969/10000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(8995636859/10000000000 : ℝ)|^41 ≤ (87677495786717/100000000000000 : ℝ)^33
        have hw : |(8995636859/10000000000 : ℝ)|=(8995636859/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-46096297/1250000000 : ℝ)|^41 ≤ (207115668313/12500000000000 : ℝ)^33
        have hw : |(-46096297/1250000000 : ℝ)|=(46096297/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1650615829/10000000000 : ℝ)|^41 ≤ (1066557885969/10000000000000 : ℝ)^33
        have hw : |(1650615829/10000000000 : ℝ)|=(1650615829/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c320037_s1_0 (p : ℝ) (hpa : (5 : ℝ) ≤ p) (hpb : p ≤ (41/8 : ℝ)) (x : Fin 3 → ℝ) :
    (-268892513/1250000000 : ℝ)*x 0 + (-1415095943/2500000000 : ℝ)*x 1 + (2190657749/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (268892513/1250000000 : ℝ)^41 ≤ (926342156707/6250000000000 : ℝ)^33 := by
    have hnat : (268892513 : ℕ)^41*6250000000000^33 ≤ 926342156707^33*1250000000^41 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      268892513 1250000000 926342156707 6250000000000 41 33 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1415095943/2500000000 : ℝ)^41 ≤ (6163675116027/12500000000000 : ℝ)^33 := by
    have hnat : (1415095943 : ℕ)^41*12500000000000^33 ≤ 6163675116027^33*2500000000^41 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1415095943 2500000000 6163675116027 12500000000000 41 33 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2190657749/5000000000 : ℝ)^41 ≤ (35869124540671/100000000000000 : ℝ)^33 := by
    have hnat : (2190657749 : ℕ)^41*100000000000000^33 ≤ 35869124540671^33*5000000000^41 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2190657749 5000000000 35869124540671 100000000000000 41 33 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (41/8 : ℝ)) 41 33 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-268892513/1250000000 : ℝ), (-1415095943/2500000000 : ℝ), (2190657749/5000000000 : ℝ)] ![(926342156707/6250000000000 : ℝ), (6163675116027/12500000000000 : ℝ), (35869124540671/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-268892513/1250000000 : ℝ)|^41 ≤ (926342156707/6250000000000 : ℝ)^33
        have hw : |(-268892513/1250000000 : ℝ)|=(268892513/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1415095943/2500000000 : ℝ)|^41 ≤ (6163675116027/12500000000000 : ℝ)^33
        have hw : |(-1415095943/2500000000 : ℝ)|=(1415095943/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2190657749/5000000000 : ℝ)|^41 ≤ (35869124540671/100000000000000 : ℝ)^33
        have hw : |(2190657749/5000000000 : ℝ)|=(2190657749/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c320037_s1_1 (p : ℝ) (hpa : (5 : ℝ) ≤ p) (hpb : p ≤ (41/8 : ℝ)) (x : Fin 3 → ℝ) :
    (2365999377/5000000000 : ℝ)*x 0 + (1712390621/5000000000 : ℝ)*x 1 + (4208223593/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2365999377/5000000000 : ℝ)^41 ≤ (986750985569/2500000000000 : ℝ)^33 := by
    have hnat : (2365999377 : ℕ)^41*2500000000000^33 ≤ 986750985569^33*5000000000^41 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2365999377 5000000000 986750985569 2500000000000 41 33 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1712390621/5000000000 : ℝ)^41 ≤ (13206464197309/50000000000000 : ℝ)^33 := by
    have hnat : (1712390621 : ℕ)^41*50000000000000^33 ≤ 13206464197309^33*5000000000^41 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1712390621 5000000000 13206464197309 50000000000000 41 33 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4208223593/10000000000 : ℝ)^41 ≤ (4264629020227/12500000000000 : ℝ)^33 := by
    have hnat : (4208223593 : ℕ)^41*12500000000000^33 ≤ 4264629020227^33*10000000000^41 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4208223593 10000000000 4264629020227 12500000000000 41 33 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (41/8 : ℝ)) 41 33 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2365999377/5000000000 : ℝ), (1712390621/5000000000 : ℝ), (4208223593/10000000000 : ℝ)] ![(986750985569/2500000000000 : ℝ), (13206464197309/50000000000000 : ℝ), (4264629020227/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2365999377/5000000000 : ℝ)|^41 ≤ (986750985569/2500000000000 : ℝ)^33
        have hw : |(2365999377/5000000000 : ℝ)|=(2365999377/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1712390621/5000000000 : ℝ)|^41 ≤ (13206464197309/50000000000000 : ℝ)^33
        have hw : |(1712390621/5000000000 : ℝ)|=(1712390621/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4208223593/10000000000 : ℝ)|^41 ≤ (4264629020227/12500000000000 : ℝ)^33
        have hw : |(4208223593/10000000000 : ℝ)|=(4208223593/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c320037_s1_2 (p : ℝ) (hpa : (5 : ℝ) ≤ p) (hpb : p ≤ (41/8 : ℝ)) (x : Fin 3 → ℝ) :
    (4708881897/10000000000 : ℝ)*x 0 + (-3435680307/10000000000 : ℝ)*x 1 + (-844323179/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4708881897/10000000000 : ℝ)^41 ≤ (39230617408051/100000000000000 : ℝ)^33 := by
    have hnat : (4708881897 : ℕ)^41*100000000000000^33 ≤ 39230617408051^33*10000000000^41 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4708881897 10000000000 39230617408051 100000000000000 41 33 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3435680307/10000000000 : ℝ)^41 ≤ (26517402879473/100000000000000 : ℝ)^33 := by
    have hnat : (3435680307 : ℕ)^41*100000000000000^33 ≤ 26517402879473^33*10000000000^41 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3435680307 10000000000 26517402879473 100000000000000 41 33 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (844323179/2000000000 : ℝ)^41 ≤ (34251979695003/100000000000000 : ℝ)^33 := by
    have hnat : (844323179 : ℕ)^41*100000000000000^33 ≤ 34251979695003^33*2000000000^41 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      844323179 2000000000 34251979695003 100000000000000 41 33 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (41/8 : ℝ)) 41 33 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4708881897/10000000000 : ℝ), (-3435680307/10000000000 : ℝ), (-844323179/2000000000 : ℝ)] ![(39230617408051/100000000000000 : ℝ), (26517402879473/100000000000000 : ℝ), (34251979695003/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4708881897/10000000000 : ℝ)|^41 ≤ (39230617408051/100000000000000 : ℝ)^33
        have hw : |(4708881897/10000000000 : ℝ)|=(4708881897/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-3435680307/10000000000 : ℝ)|^41 ≤ (26517402879473/100000000000000 : ℝ)^33
        have hw : |(-3435680307/10000000000 : ℝ)|=(3435680307/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-844323179/2000000000 : ℝ)|^41 ≤ (34251979695003/100000000000000 : ℝ)^33
        have hw : |(-844323179/2000000000 : ℝ)|=(844323179/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c320037_s1_6 (p : ℝ) (hpa : (5 : ℝ) ≤ p) (hpb : p ≤ (41/8 : ℝ)) (x : Fin 3 → ℝ) :
    (3009865847/5000000000 : ℝ)*x 0 + (-3493811899/10000000000 : ℝ)*x 1 + (2704320561/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (3009865847/5000000000 : ℝ)^41 ≤ (10645627953307/20000000000000 : ℝ)^33 := by
    have hnat : (3009865847 : ℕ)^41*20000000000000^33 ≤ 10645627953307^33*5000000000^41 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3009865847 5000000000 10645627953307 20000000000000 41 33 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3493811899/10000000000 : ℝ)^41 ≤ (27075984175783/100000000000000 : ℝ)^33 := by
    have hnat : (3493811899 : ℕ)^41*100000000000000^33 ≤ 27075984175783^33*10000000000^41 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3493811899 10000000000 27075984175783 100000000000000 41 33 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2704320561/10000000000 : ℝ)^41 ≤ (984793801983/5000000000000 : ℝ)^33 := by
    have hnat : (2704320561 : ℕ)^41*5000000000000^33 ≤ 984793801983^33*10000000000^41 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2704320561 10000000000 984793801983 5000000000000 41 33 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (41/8 : ℝ)) 41 33 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(3009865847/5000000000 : ℝ), (-3493811899/10000000000 : ℝ), (2704320561/10000000000 : ℝ)] ![(10645627953307/20000000000000 : ℝ), (27075984175783/100000000000000 : ℝ), (984793801983/5000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(3009865847/5000000000 : ℝ)|^41 ≤ (10645627953307/20000000000000 : ℝ)^33
        have hw : |(3009865847/5000000000 : ℝ)|=(3009865847/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-3493811899/10000000000 : ℝ)|^41 ≤ (27075984175783/100000000000000 : ℝ)^33
        have hw : |(-3493811899/10000000000 : ℝ)|=(3493811899/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2704320561/10000000000 : ℝ)|^41 ≤ (984793801983/5000000000000 : ℝ)^33
        have hw : |(2704320561/10000000000 : ℝ)|=(2704320561/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_c320037 (p : ℝ) (hpa : (5 : ℝ) ≤ p) (hpb : p ≤ (41/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (4693/2500 : ℝ) (1059/625 : ℝ) (80273/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, false, false], ![true, false, true]]) : False := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : RawLinearData _ _ X N P T := raw_linear_data (by linarith : (1 : ℝ) ≤ p) X hX.raw
  have bounds := raw_linear_data_bounds f (by norm_num)
  have main0 : (80273/100000 : ℝ)*P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.main 0
    change (80273/100000 : ℝ)*P 0 ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order0 : 0 ≤ ((1 : ℝ)*(X 1 2+X 2 2)) ∧ ((1 : ℝ)*(X 1 2+X 2 2)) ≤ ((1 : ℝ)*(X 1 1+X 2 1)) ∧ ((1 : ℝ)*(X 1 1+X 2 1)) ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.ordered 0
    change 0 ≤ ((1 : ℝ)*pair X 0 2) ∧ ((1 : ℝ)*pair X 0 2) ≤ ((1 : ℝ)*pair X 0 1) ∧ ((1 : ℝ)*pair X 0 1) ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main1 : (80273/100000 : ℝ)*P 1 ≤ ((-1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.main 1
    change (80273/100000 : ℝ)*P 1 ≤ ((-1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order1 : 0 ≤ ((-1 : ℝ)*(X 0 2+X 2 2)) ∧ ((-1 : ℝ)*(X 0 2+X 2 2)) ≤ ((1 : ℝ)*(X 0 0+X 2 0)) ∧ ((1 : ℝ)*(X 0 0+X 2 0)) ≤ ((-1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.ordered 1
    change 0 ≤ ((-1 : ℝ)*pair X 1 2) ∧ ((-1 : ℝ)*pair X 1 2) ≤ ((1 : ℝ)*pair X 1 0) ∧ ((1 : ℝ)*pair X 1 0) ≤ ((-1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main2 : (80273/100000 : ℝ)*P 2 ≤ ((1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.main 2
    change (80273/100000 : ℝ)*P 2 ≤ ((1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order2 : 0 ≤ ((-1 : ℝ)*(X 0 1+X 1 1)) ∧ ((-1 : ℝ)*(X 0 1+X 1 1)) ≤ ((1 : ℝ)*(X 0 0+X 1 0)) ∧ ((1 : ℝ)*(X 0 0+X 1 0)) ≤ ((1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.ordered 2
    change 0 ≤ ((-1 : ℝ)*pair X 2 1) ∧ ((-1 : ℝ)*pair X 2 1) ≤ ((1 : ℝ)*pair X 2 0) ∧ ((1 : ℝ)*pair X 2 0) ≤ ((1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have base3 : ((1 : ℝ)*N 1+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 1]
  have base13 : ((1 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    linarith only [(f.coord 0 2).2]
  have base21 : ((1 : ℝ)*X 2 0+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    linarith only [(f.coord 2 0).2]
  have base39 : ((-1 : ℝ)*X 1 2+(-1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order0.1]
  have base40 : ((-1 : ℝ)*X 1 1+(1 : ℝ)*X 1 2+(-1 : ℝ)*X 2 1+(1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order0.2.1]
  have base49 : ((1 : ℝ)*X 0 2+(1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order1.1]
  have base59 : ((1 : ℝ)*X 0 1+(1 : ℝ)*X 1 1) ≤ (0 : ℝ) := by
    linarith only [order2.1]
  have base60 : ((-1 : ℝ)*X 0 0+(-1 : ℝ)*X 0 1+(-1 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1) ≤ (0 : ℝ) := by
    linarith only [order2.2.1]
  have base62 : ((-1 : ℝ)*X 0 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 0).1]
  have base63 : ((1 : ℝ)*X 0 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 0).2]
  have base64 : ((-1 : ℝ)*X 0 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 1).1]
  have base65 : ((1 : ℝ)*X 0 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 1).2]
  have base66 : ((-1 : ℝ)*X 0 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 2).1]
  have base67 : ((1 : ℝ)*X 0 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 2).2]
  have base68 : ((-1 : ℝ)*X 1 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 0).1]
  have base69 : ((1 : ℝ)*X 1 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 0).2]
  have base70 : ((-1 : ℝ)*X 1 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 1).1]
  have base71 : ((1 : ℝ)*X 1 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 1).2]
  have base72 : ((-1 : ℝ)*X 1 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 2).1]
  have base73 : ((1 : ℝ)*X 1 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 2).2]
  have base74 : ((-1 : ℝ)*X 2 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 0).1]
  have base75 : ((1 : ℝ)*X 2 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 0).2]
  have base76 : ((-1 : ℝ)*X 2 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 1).1]
  have base77 : ((1 : ℝ)*X 2 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 1).2]
  have base78 : ((-1 : ℝ)*X 2 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 2).1]
  have base79 : ((1 : ℝ)*X 2 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 2).2]
  have base80 : ((-1 : ℝ)*N 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 0).1]
  have base81 : ((1 : ℝ)*N 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 0).2]
  have base82 : ((-1 : ℝ)*N 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 1).1]
  have base83 : ((1 : ℝ)*N 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 1).2]
  have base84 : ((-1 : ℝ)*N 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 2).1]
  have base85 : ((1 : ℝ)*N 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 2).2]
  have base86 : ((-1 : ℝ)*P 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 0).1]
  have base87 : ((1 : ℝ)*P 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 0).2]
  have base88 : ((-1 : ℝ)*P 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 1).1]
  have base89 : ((1 : ℝ)*P 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 1).2]
  have base90 : ((-1 : ℝ)*P 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 2).1]
  have base91 : ((1 : ℝ)*P 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 2).2]
  have base92 : ((-1 : ℝ)*T) ≤ (3 : ℝ) := by
    linarith only [bounds.2.2.2.1]
  have base93 : ((1 : ℝ)*T) ≤ (3 : ℝ) := by
    linarith only [bounds.2.2.2.2]
  have s0_pow0 : (1 : ℝ) ^ (5 : ℝ) ≤ (1 : ℝ) := by
    have hpowers : (1 : ℝ)^5 ≤ (1 : ℝ)^1 := by
      have hnat : (1 : ℕ)^5*1^1 ≤ 1^1*1^5 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        1 1 1 1 5 1 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (1 : ℝ)) (X := (1 : ℝ)) (by norm_num) (by norm_num) 5 1 (by norm_num) hpowers
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using h
  have s0_corner0a : (2 : ℝ) ≤ (11486983549970351/10000000000000000 : ℝ) ^ (5 : ℝ) := by
    have hpowers : (2 : ℝ)^1 ≤ (11486983549970351/10000000000000000 : ℝ)^5 := by
      have hnat : (2 : ℕ)^1*10000000000000000^5 ≤ 11486983549970351^5*1^1 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2 1 11486983549970351 10000000000000000 1 5 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (11486983549970351/10000000000000000 : ℝ)) (X := (2 : ℝ)) (by norm_num) 5 1 (by norm_num) hpowers
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using h
  have s0_corner0b : (3 : ℝ) ≤ (6228654698077587/5000000000000000 : ℝ) ^ (5 : ℝ) := by
    have hpowers : (3 : ℝ)^1 ≤ (6228654698077587/5000000000000000 : ℝ)^5 := by
      have hnat : (3 : ℕ)^1*5000000000000000^5 ≤ 6228654698077587^5*1^1 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        3 1 6228654698077587 5000000000000000 1 5 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (6228654698077587/5000000000000000 : ℝ)) (X := (3 : ℝ)) (by norm_num) 5 1 (by norm_num) hpowers
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using h
  have major_s0_0 : P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0))+(1486983549970351/10000000000000000 : ℝ)*((1 : ℝ)*(X 1 1+X 2 1))+(970325846184823/10000000000000000 : ℝ)*((1 : ℝ)*(X 1 2+X 2 2)) := by
    have hh := chart_majorant (a := (5 : ℝ)) (rho := (1 : ℝ)) (alpha := (1486983549970351/10000000000000000 : ℝ)) (beta := (970325846184823/10000000000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s0_pow0,s0_corner0a]) (by linarith only [s0_pow0,s0_corner0b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, false, false], ![true, false, true]] hX 0 (by
        change ((1 : ℝ)*pair X 0 1) ≤ (1 : ℝ)*((1 : ℝ)*pair X 0 0)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [order0.2.2])
    change lpNorm p (pair X 0) ≤ ((1 : ℝ)*pair X 0 0)+(1486983549970351/10000000000000000 : ℝ)*((1 : ℝ)*pair X 0 1)+(970325846184823/10000000000000000 : ℝ)*((1 : ℝ)*pair X 0 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s0_pow1 : (1 : ℝ) ^ (5 : ℝ) ≤ (1 : ℝ) := by
    have hpowers : (1 : ℝ)^5 ≤ (1 : ℝ)^1 := by
      have hnat : (1 : ℕ)^5*1^1 ≤ 1^1*1^5 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        1 1 1 1 5 1 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (1 : ℝ)) (X := (1 : ℝ)) (by norm_num) (by norm_num) 5 1 (by norm_num) hpowers
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using h
  have s0_corner1a : (2 : ℝ) ≤ (11486983549970351/10000000000000000 : ℝ) ^ (5 : ℝ) := by
    have hpowers : (2 : ℝ)^1 ≤ (11486983549970351/10000000000000000 : ℝ)^5 := by
      have hnat : (2 : ℕ)^1*10000000000000000^5 ≤ 11486983549970351^5*1^1 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2 1 11486983549970351 10000000000000000 1 5 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (11486983549970351/10000000000000000 : ℝ)) (X := (2 : ℝ)) (by norm_num) 5 1 (by norm_num) hpowers
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using h
  have s0_corner1b : (3 : ℝ) ≤ (6228654698077587/5000000000000000 : ℝ) ^ (5 : ℝ) := by
    have hpowers : (3 : ℝ)^1 ≤ (6228654698077587/5000000000000000 : ℝ)^5 := by
      have hnat : (3 : ℕ)^1*5000000000000000^5 ≤ 6228654698077587^5*1^1 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        3 1 6228654698077587 5000000000000000 1 5 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (6228654698077587/5000000000000000 : ℝ)) (X := (3 : ℝ)) (by norm_num) 5 1 (by norm_num) hpowers
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using h
  have major_s0_1 : P 1 ≤ ((-1 : ℝ)*(X 0 1+X 2 1))+(1486983549970351/10000000000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 2 0))+(970325846184823/10000000000000000 : ℝ)*((-1 : ℝ)*(X 0 2+X 2 2)) := by
    have hh := chart_majorant (a := (5 : ℝ)) (rho := (1 : ℝ)) (alpha := (1486983549970351/10000000000000000 : ℝ)) (beta := (970325846184823/10000000000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s0_pow1,s0_corner1a]) (by linarith only [s0_pow1,s0_corner1b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, false, false], ![true, false, true]] hX 1 (by
        change ((1 : ℝ)*pair X 1 0) ≤ (1 : ℝ)*((-1 : ℝ)*pair X 1 1)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [order1.2.2])
    change lpNorm p (pair X 1) ≤ ((-1 : ℝ)*pair X 1 1)+(1486983549970351/10000000000000000 : ℝ)*((1 : ℝ)*pair X 1 0)+(970325846184823/10000000000000000 : ℝ)*((-1 : ℝ)*pair X 1 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s0_pow2 : (1 : ℝ) ^ (5 : ℝ) ≤ (1 : ℝ) := by
    have hpowers : (1 : ℝ)^5 ≤ (1 : ℝ)^1 := by
      have hnat : (1 : ℕ)^5*1^1 ≤ 1^1*1^5 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        1 1 1 1 5 1 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (1 : ℝ)) (X := (1 : ℝ)) (by norm_num) (by norm_num) 5 1 (by norm_num) hpowers
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using h
  have s0_corner2a : (2 : ℝ) ≤ (11486983549970351/10000000000000000 : ℝ) ^ (5 : ℝ) := by
    have hpowers : (2 : ℝ)^1 ≤ (11486983549970351/10000000000000000 : ℝ)^5 := by
      have hnat : (2 : ℕ)^1*10000000000000000^5 ≤ 11486983549970351^5*1^1 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2 1 11486983549970351 10000000000000000 1 5 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (11486983549970351/10000000000000000 : ℝ)) (X := (2 : ℝ)) (by norm_num) 5 1 (by norm_num) hpowers
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using h
  have s0_corner2b : (3 : ℝ) ≤ (6228654698077587/5000000000000000 : ℝ) ^ (5 : ℝ) := by
    have hpowers : (3 : ℝ)^1 ≤ (6228654698077587/5000000000000000 : ℝ)^5 := by
      have hnat : (3 : ℕ)^1*5000000000000000^5 ≤ 6228654698077587^5*1^1 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        3 1 6228654698077587 5000000000000000 1 5 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (6228654698077587/5000000000000000 : ℝ)) (X := (3 : ℝ)) (by norm_num) 5 1 (by norm_num) hpowers
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using h
  have major_s0_2 : P 2 ≤ ((1 : ℝ)*(X 0 2+X 1 2))+(1486983549970351/10000000000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 1 0))+(970325846184823/10000000000000000 : ℝ)*((-1 : ℝ)*(X 0 1+X 1 1)) := by
    have hh := chart_majorant (a := (5 : ℝ)) (rho := (1 : ℝ)) (alpha := (1486983549970351/10000000000000000 : ℝ)) (beta := (970325846184823/10000000000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s0_pow2,s0_corner2a]) (by linarith only [s0_pow2,s0_corner2b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, false, false], ![true, false, true]] hX 2 (by
        change ((1 : ℝ)*pair X 2 0) ≤ (1 : ℝ)*((1 : ℝ)*pair X 2 2)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [order2.2.2])
    change lpNorm p (pair X 2) ≤ ((1 : ℝ)*pair X 2 2)+(1486983549970351/10000000000000000 : ℝ)*((1 : ℝ)*pair X 2 0)+(970325846184823/10000000000000000 : ℝ)*((-1 : ℝ)*pair X 2 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have sp_s0_0 : ((-417371291/5000000000 : ℝ)*X 0 0+(-1734458901/2500000000 : ℝ)*X 0 1+(3990098249/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c320037_s0_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_1 : ((4931656887/10000000000 : ℝ)*X 1 0+(3104198529/10000000000 : ℝ)*X 1 1+(860585997/2000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c320037_s0_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_2 : ((2465829211/5000000000 : ℝ)*X 2 0+(-3012168837/10000000000 : ℝ)*X 2 1+(-2193722851/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c320037_s0_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_6 : ((3948044067/5000000000 : ℝ)*X 0 0+(-1366426069/10000000000 : ℝ)*X 0 1+(37533713/156250000 : ℝ)*X 0 2+(3948044067/5000000000 : ℝ)*X 1 0+(-1366426069/10000000000 : ℝ)*X 1 1+(37533713/156250000 : ℝ)*X 1 2+(3948044067/5000000000 : ℝ)*X 2 0+(-1366426069/10000000000 : ℝ)*X 2 1+(37533713/156250000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c320037_s0_6 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_7 : ((-670102713/10000000000 : ℝ)*X 0 0+(-4103162163/5000000000 : ℝ)*X 0 1+(1274298481/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c320037_s0_7 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_8 : ((477541813/1000000000 : ℝ)*X 1 0+(720718461/2500000000 : ℝ)*X 1 1+(2331449731/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c320037_s0_8 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_9 : ((4775418263/10000000000 : ℝ)*X 2 0+(-2417242643/10000000000 : ℝ)*X 2 1+(-633089689/1250000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c320037_s0_9 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_13 : ((297138653/400000000 : ℝ)*X 0 0+(-85463653/2500000000 : ℝ)*X 0 1+(373039099/1000000000 : ℝ)*X 0 2+(297138653/400000000 : ℝ)*X 1 0+(-85463653/2500000000 : ℝ)*X 1 1+(373039099/1000000000 : ℝ)*X 1 2+(297138653/400000000 : ℝ)*X 2 0+(-85463653/2500000000 : ℝ)*X 2 1+(373039099/1000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c320037_s0_13 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_14 : ((-27195323/2500000000 : ℝ)*X 0 0+(-6722629767/10000000000 : ℝ)*X 0 1+(37167497/80000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c320037_s0_14 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_15 : ((2284988647/5000000000 : ℝ)*X 1 0+(49228371/156250000 : ℝ)*X 1 1+(462750549/1000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c320037_s0_15 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_16 : ((2846537873/5000000000 : ℝ)*X 2 0+(-653812531/2500000000 : ℝ)*X 2 1+(-3940689661/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c320037_s0_16 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_20 : ((8975819579/10000000000 : ℝ)*X 0 0+(-10076821/100000000 : ℝ)*X 0 1+(1146990491/10000000000 : ℝ)*X 0 2+(8975819579/10000000000 : ℝ)*X 1 0+(-10076821/100000000 : ℝ)*X 1 1+(1146990491/10000000000 : ℝ)*X 1 2+(8975819579/10000000000 : ℝ)*X 2 0+(-10076821/100000000 : ℝ)*X 2 1+(1146990491/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c320037_s0_20 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_21 : ((-147347319/10000000000 : ℝ)*X 0 0+(-954403259/1250000000 : ℝ)*X 0 1+(3584511817/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c320037_s0_21 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_22 : ((353406883/625000000 : ℝ)*X 1 0+(695034873/2500000000 : ℝ)*X 1 1+(1226253/3200000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c320037_s0_22 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_23 : ((570347581/1250000000 : ℝ)*X 2 0+(-3081304281/10000000000 : ℝ)*X 2 1+(-2348762849/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c320037_s0_23 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_27 : ((8995636859/10000000000 : ℝ)*X 0 0+(-46096297/1250000000 : ℝ)*X 0 1+(1650615829/10000000000 : ℝ)*X 0 2+(8995636859/10000000000 : ℝ)*X 1 0+(-46096297/1250000000 : ℝ)*X 1 1+(1650615829/10000000000 : ℝ)*X 1 2+(8995636859/10000000000 : ℝ)*X 2 0+(-46096297/1250000000 : ℝ)*X 2 1+(1650615829/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c320037_s0_27 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have ratio_s0_0 : (0 : ℝ) ≤ ((2473/12500 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(2473/12500 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (19937564395377509724957/5000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (1784447/500000000000 : ℝ)*(base3) + (810226108247/1000000000000 : ℝ)*(base40) + (9998173373/8000000000 : ℝ)*(base49) + (118514076069/250000000000 : ℝ)*(base59) + (3783833757227/1000000000000 : ℝ)*(major_s0_0) + (3783833757227/1000000000000 : ℝ)*(major_s0_1) + (3783833757227/1000000000000 : ℝ)*(major_s0_2) + (5551954426971/1000000000000 : ℝ)*(sp_s0_7) + (2775946760639/500000000000 : ℝ)*(sp_s0_8) + (1387992475087/250000000000 : ℝ)*(sp_s0_9) + (503919009389/250000000000 : ℝ)*(sp_s0_13) + (24156611/250000000000 : ℝ)*(sp_s0_15) + (16075929/500000000000 : ℝ)*(sp_s0_21) + (16678481/1000000000000 : ℝ)*(sp_s0_23) + (40313592129/20000000000 : ℝ)*(f.failure) + (5551986578829/1000000000000 : ℝ)*(f.sum) + (182601555523323/5000000000000000000000000000 : ℝ)*base62 + (2389551040034179/10000000000000000000000000000 : ℝ)*base65 + (2528115918034179/10000000000000000000000000000 : ℝ)*base67 + (707505594023323/10000000000000000000000000000 : ℝ)*base68 + (39481816501357/1250000000000000000000000000 : ℝ)*base71 + (2378054882034179/10000000000000000000000000000 : ℝ)*base72 + (3599664130023323/10000000000000000000000000000 : ℝ)*base74 + (4011553978976677/10000000000000000000000000000 : ℝ)*base77 + (2353789237/5000000000000000000000 : ℝ)*base79 + (1/1000000000000 : ℝ)*base82 + (47/50000000000000 : ℝ)*base87 + (47/50000000000000 : ℝ)*base89 + (47/50000000000000 : ℝ)*base91 + hcertificate_margin
  have ratio_s0_1 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-17279/50000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(-17279/50000 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (3865313180551127067117/250000000000000000000000000 : ℝ) := by norm_num
    linear_combination (1808463/250000000000 : ℝ)*(base39) + (216603208303/100000000000 : ℝ)*(base40) + (971968133287/1000000000000 : ℝ)*(base49) + (606831523603/100000000000 : ℝ)*(major_s0_0) + (606831523603/100000000000 : ℝ)*(major_s0_1) + (606831523603/100000000000 : ℝ)*(major_s0_2) + (38759717/1000000000000 : ℝ)*(sp_s0_0) + (25470317/1000000000000 : ℝ)*(sp_s0_6) + (243752317/1000000000000 : ℝ)*(sp_s0_8) + (2225986183111/250000000000 : ℝ)*(sp_s0_14) + (2225934934961/250000000000 : ℝ)*(sp_s0_15) + (8903983492161/1000000000000 : ℝ)*(sp_s0_16) + (3232488364401/1000000000000 : ℝ)*(sp_s0_20) + (127991421/1000000000000 : ℝ)*(sp_s0_27) + (161632091307/50000000000 : ℝ)*(f.failure) + (8903983492161/1000000000000 : ℝ)*(f.sum) + (390787538994653/500000000000000000000000000 : ℝ)*base63 + (682867336377269/1000000000000000000000000000 : ℝ)*base64 + (629159947422731/1000000000000000000000000000 : ℝ)*base67 + (1228070642494653/1000000000000000000000000000 : ℝ)*base69 + (16545879960327/125000000000000000000000000 : ℝ)*base70 + (1204163799077269/1000000000000000000000000000 : ℝ)*base73 + (1248888866494653/1000000000000000000000000000 : ℝ)*base75 + (618753370005347/1000000000000000000000000000 : ℝ)*base76 + (5587524177/10000000000000000000000 : ℝ)*base79 + (1/125000000000000 : ℝ)*base87 + (1/125000000000000 : ℝ)*base89 + (1/125000000000000 : ℝ)*base91 + (1/1000000000000 : ℝ)*base92 + hcertificate_margin
  have ratio_s0_2 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(5251/12500 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(5251/12500 : ℝ)*X 1 2) := by
    have hcertificate_margin : (0 : ℝ) ≤ (20289369526617030909927/2500000000000000000000000000 : ℝ) := by norm_num
    linear_combination (1184669703169/500000000000 : ℝ)*(base40) + (692295170249/500000000000 : ℝ)*(base49) + (267953650581/1000000000000 : ℝ)*(base59) + (6242668965393/1000000000000 : ℝ)*(major_s0_0) + (6242668965393/1000000000000 : ℝ)*(major_s0_1) + (6242668965393/1000000000000 : ℝ)*(major_s0_2) + (369409/40000000000 : ℝ)*(sp_s0_1) + (21685031/250000000000 : ℝ)*(sp_s0_2) + (32158219/1000000000000 : ℝ)*(sp_s0_7) + (22285087/500000000000 : ℝ)*(sp_s0_20) + (9159781564331/1000000000000 : ℝ)*(sp_s0_21) + (366392179493/40000000000 : ℝ)*(sp_s0_22) + (4579863491213/500000000000 : ℝ)*(sp_s0_23) + (665095386561/200000000000 : ℝ)*(sp_s0_27) + (3325521502979/1000000000000 : ℝ)*(f.failure) + (183196274451/20000000000 : ℝ)*(f.sum) + (1942958242562943/5000000000000000000000000000 : ℝ)*base63 + (479010362830439/10000000000000000000000000000 : ℝ)*base64 + (2779230447169561/10000000000000000000000000000 : ℝ)*base67 + (4434124579062943/10000000000000000000000000000 : ℝ)*base69 + (427564189845937/1250000000000000000000000000 : ℝ)*base70 + (5365368139830439/10000000000000000000000000000 : ℝ)*base73 + (4629680378062943/10000000000000000000000000000 : ℝ)*base75 + (4942455430937057/10000000000000000000000000000 : ℝ)*base76 + (6301544617/10000000000000000000000 : ℝ)*base79 + (2053/2500000000000000 : ℝ)*base86 + (2053/2500000000000000 : ℝ)*base88 + (2053/2500000000000000 : ℝ)*base90 + hcertificate_margin
  have s1_pow0 : (2473/12500 : ℝ) ^ (5 : ℝ) ≤ (30308923864240487/100000000000000000000 : ℝ) := by
    have hpowers : (2473/12500 : ℝ)^5 ≤ (30308923864240487/100000000000000000000 : ℝ)^1 := by
      have hnat : (2473 : ℕ)^5*100000000000000000000^1 ≤ 30308923864240487^1*12500^5 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2473 12500 30308923864240487 100000000000000000000 5 1 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (2473/12500 : ℝ)) (X := (30308923864240487/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 5 1 (by norm_num) hpowers
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using h
  have s1_corner0a : (100030308923864240487/100000000000000000000 : ℝ) ≤ (5000303052500089/5000000000000000 : ℝ) ^ (5 : ℝ) := by
    have hpowers : (100030308923864240487/100000000000000000000 : ℝ)^1 ≤ (5000303052500089/5000000000000000 : ℝ)^5 := by
      have hnat : (100030308923864240487 : ℕ)^1*5000000000000000^5 ≤ 5000303052500089^5*100000000000000000000^1 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        100030308923864240487 100000000000000000000 5000303052500089 5000000000000000 1 5 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5000303052500089/5000000000000000 : ℝ)) (X := (100030308923864240487/100000000000000000000 : ℝ)) (by norm_num) 5 1 (by norm_num) hpowers
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using h
  have s1_corner0b : (50030308923864240487/50000000000000000000 : ℝ) ≤ (2500303015774891/2500000000000000 : ℝ) ^ (5 : ℝ) := by
    have hpowers : (50030308923864240487/50000000000000000000 : ℝ)^1 ≤ (2500303015774891/2500000000000000 : ℝ)^5 := by
      have hnat : (50030308923864240487 : ℕ)^1*2500000000000000^5 ≤ 2500303015774891^5*50000000000000000000^1 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50030308923864240487 50000000000000000000 2500303015774891 2500000000000000 1 5 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2500303015774891/2500000000000000 : ℝ)) (X := (50030308923864240487/50000000000000000000 : ℝ)) (by norm_num) 5 1 (by norm_num) hpowers
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using h
  have major_s1_0 : P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0))+(303052500089/989200000000000 : ℝ)*((1 : ℝ)*(X 1 1+X 2 1))+(302979049693/989200000000000 : ℝ)*((1 : ℝ)*(X 1 2+X 2 2)) := by
    have hh := chart_majorant (a := (5 : ℝ)) (rho := (2473/12500 : ℝ)) (alpha := (303052500089/989200000000000 : ℝ)) (beta := (302979049693/989200000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s1_pow0,s1_corner0a]) (by linarith only [s1_pow0,s1_corner0b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, false, false], ![true, false, true]] hX 0 (by
        change ((1 : ℝ)*pair X 0 1) ≤ (2473/12500 : ℝ)*((1 : ℝ)*pair X 0 0)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s0_0])
    change lpNorm p (pair X 0) ≤ ((1 : ℝ)*pair X 0 0)+(303052500089/989200000000000 : ℝ)*((1 : ℝ)*pair X 0 1)+(302979049693/989200000000000 : ℝ)*((1 : ℝ)*pair X 0 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s1_pow1 : (17279/50000 : ℝ) ^ (5 : ℝ) ≤ (12322051232248333/2500000000000000000 : ℝ) := by
    have hpowers : (17279/50000 : ℝ)^5 ≤ (12322051232248333/2500000000000000000 : ℝ)^1 := by
      have hnat : (17279 : ℕ)^5*2500000000000000000^1 ≤ 12322051232248333^1*50000^5 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        17279 50000 12322051232248333 2500000000000000000 5 1 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (17279/50000 : ℝ)) (X := (12322051232248333/2500000000000000000 : ℝ)) (by norm_num) (by norm_num) 5 1 (by norm_num) hpowers
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using h
  have s1_corner1a : (2512322051232248333/2500000000000000000 : ℝ) ≤ (10009838263644927/10000000000000000 : ℝ) ^ (5 : ℝ) := by
    have hpowers : (2512322051232248333/2500000000000000000 : ℝ)^1 ≤ (10009838263644927/10000000000000000 : ℝ)^5 := by
      have hnat : (2512322051232248333 : ℕ)^1*10000000000000000^5 ≤ 10009838263644927^5*2500000000000000000^1 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2512322051232248333 2500000000000000000 10009838263644927 10000000000000000 1 5 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10009838263644927/10000000000000000 : ℝ)) (X := (2512322051232248333/2500000000000000000 : ℝ)) (by norm_num) 5 1 (by norm_num) hpowers
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using h
  have s1_corner1b : (1262322051232248333/1250000000000000000 : ℝ) ≤ (1001963800014457/1000000000000000 : ℝ) ^ (5 : ℝ) := by
    have hpowers : (1262322051232248333/1250000000000000000 : ℝ)^1 ≤ (1001963800014457/1000000000000000 : ℝ)^5 := by
      have hnat : (1262322051232248333 : ℕ)^1*1000000000000000^5 ≤ 1001963800014457^5*1250000000000000000^1 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        1262322051232248333 1250000000000000000 1001963800014457 1000000000000000 1 5 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (1001963800014457/1000000000000000 : ℝ)) (X := (1262322051232248333/1250000000000000000 : ℝ)) (by norm_num) 5 1 (by norm_num) hpowers
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using h
  have major_s1_1 : P 1 ≤ ((-1 : ℝ)*(X 0 1+X 2 1))+(9838263644927/3455800000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 2 0))+(9799736499643/3455800000000000 : ℝ)*((-1 : ℝ)*(X 0 2+X 2 2)) := by
    have hh := chart_majorant (a := (5 : ℝ)) (rho := (17279/50000 : ℝ)) (alpha := (9838263644927/3455800000000000 : ℝ)) (beta := (9799736499643/3455800000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s1_pow1,s1_corner1a]) (by linarith only [s1_pow1,s1_corner1b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, false, false], ![true, false, true]] hX 1 (by
        change ((1 : ℝ)*pair X 1 0) ≤ (17279/50000 : ℝ)*((-1 : ℝ)*pair X 1 1)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s0_1])
    change lpNorm p (pair X 1) ≤ ((-1 : ℝ)*pair X 1 1)+(9838263644927/3455800000000000 : ℝ)*((1 : ℝ)*pair X 1 0)+(9799736499643/3455800000000000 : ℝ)*((-1 : ℝ)*pair X 1 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s1_pow2 : (5251/12500 : ℝ) ^ (5 : ℝ) ≤ (654078736326762701/50000000000000000000 : ℝ) := by
    have hpowers : (5251/12500 : ℝ)^5 ≤ (654078736326762701/50000000000000000000 : ℝ)^1 := by
      have hnat : (5251 : ℕ)^5*50000000000000000000^1 ≤ 654078736326762701^1*12500^5 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        5251 12500 654078736326762701 50000000000000000000 5 1 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (5251/12500 : ℝ)) (X := (654078736326762701/50000000000000000000 : ℝ)) (by norm_num) (by norm_num) 5 1 (by norm_num) hpowers
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using h
  have s1_corner2a : (50654078736326762701/50000000000000000000 : ℝ) ≤ (2506506828042309/2500000000000000 : ℝ) ^ (5 : ℝ) := by
    have hpowers : (50654078736326762701/50000000000000000000 : ℝ)^1 ≤ (2506506828042309/2500000000000000 : ℝ)^5 := by
      have hnat : (50654078736326762701 : ℕ)^1*2500000000000000^5 ≤ 2506506828042309^5*50000000000000000000^1 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50654078736326762701 50000000000000000000 2506506828042309 2500000000000000 1 5 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2506506828042309/2500000000000000 : ℝ)) (X := (50654078736326762701/50000000000000000000 : ℝ)) (by norm_num) 5 1 (by norm_num) hpowers
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using h
  have s1_corner2b : (25654078736326762701/25000000000000000000 : ℝ) ≤ (10051787132521543/10000000000000000 : ℝ) ^ (5 : ℝ) := by
    have hpowers : (25654078736326762701/25000000000000000000 : ℝ)^1 ≤ (10051787132521543/10000000000000000 : ℝ)^5 := by
      have hnat : (25654078736326762701 : ℕ)^1*10000000000000000^5 ≤ 10051787132521543^5*25000000000000000000^1 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        25654078736326762701 25000000000000000000 10051787132521543 10000000000000000 1 5 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10051787132521543/10000000000000000 : ℝ)) (X := (25654078736326762701/25000000000000000000 : ℝ)) (by norm_num) 5 1 (by norm_num) hpowers
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,div_one] using h
  have major_s1_2 : P 2 ≤ ((1 : ℝ)*(X 0 2+X 1 2))+(6506828042309/1050200000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 1 0))+(25759820352307/4200800000000000 : ℝ)*((-1 : ℝ)*(X 0 1+X 1 1)) := by
    have hh := chart_majorant (a := (5 : ℝ)) (rho := (5251/12500 : ℝ)) (alpha := (6506828042309/1050200000000000 : ℝ)) (beta := (25759820352307/4200800000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s1_pow2,s1_corner2a]) (by linarith only [s1_pow2,s1_corner2b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, false, false], ![true, false, true]] hX 2 (by
        change ((1 : ℝ)*pair X 2 0) ≤ (5251/12500 : ℝ)*((1 : ℝ)*pair X 2 2)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s0_2])
    change lpNorm p (pair X 2) ≤ ((1 : ℝ)*pair X 2 2)+(6506828042309/1050200000000000 : ℝ)*((1 : ℝ)*pair X 2 0)+(25759820352307/4200800000000000 : ℝ)*((-1 : ℝ)*pair X 2 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have sp_s1_0 : ((-268892513/1250000000 : ℝ)*X 0 0+(-1415095943/2500000000 : ℝ)*X 0 1+(2190657749/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c320037_s1_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_1 : ((2365999377/5000000000 : ℝ)*X 1 0+(1712390621/5000000000 : ℝ)*X 1 1+(4208223593/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c320037_s1_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_2 : ((4708881897/10000000000 : ℝ)*X 2 0+(-3435680307/10000000000 : ℝ)*X 2 1+(-844323179/2000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c320037_s1_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_6 : ((3009865847/5000000000 : ℝ)*X 0 0+(-3493811899/10000000000 : ℝ)*X 0 1+(2704320561/10000000000 : ℝ)*X 0 2+(3009865847/5000000000 : ℝ)*X 1 0+(-3493811899/10000000000 : ℝ)*X 1 1+(2704320561/10000000000 : ℝ)*X 1 2+(3009865847/5000000000 : ℝ)*X 2 0+(-3493811899/10000000000 : ℝ)*X 2 1+(2704320561/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c320037_s1_6 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have hsep : (-10329/1250 : ℝ) < ((-4693/2500 : ℝ)*P 0+(-4693/2500 : ℝ)*P 1+(-4693/2500 : ℝ)*P 2+(1 : ℝ)*T) := by
    have hcertificate_margin : (-10329/1250 : ℝ) < (-3661186521536853330014232345210909/448760615434000000000000000000000 : ℝ) := by norm_num
    linear_combination (1741/1000000000000 : ℝ)*(base13) + (817/1000000000000 : ℝ)*(base21) + (129992402867/1000000000000 : ℝ)*(base39) + (296458664877/500000000000 : ℝ)*(base40) + (102488680869/250000000000 : ℝ)*(base49) + (89/125000000000 : ℝ)*(base59) + (651/1000000000000 : ℝ)*(base60) + (4693/2500 : ℝ)*(major_s1_0) + (4693/2500 : ℝ)*(major_s1_1) + (4693/2500 : ℝ)*(major_s1_2) + (543895994521/200000000000 : ℝ)*(sp_s1_0) + (1359739987173/500000000000 : ℝ)*(sp_s1_1) + (2719479973529/1000000000000 : ℝ)*(sp_s1_2) + (1 : ℝ)*(sp_s1_6) + (1359739987173/500000000000 : ℝ)*(f.sum) + (4327460581424447083/22683007250000000000000000000 : ℝ)*base62 + (172548096830947/2625500000000000000000000 : ℝ)*base64 + (7675246803891/17279000000000000000000000 : ℝ)*base66 + (2106574901471/13127500000000000000000000 : ℝ)*base68 + (6289426646539941/32464307500000000000000000000 : ℝ)*base71 + (2641415212597/12365000000000000000000000 : ℝ)*base72 + (32996010454680127/172790000000000000000000000 : ℝ)*base74 + (1630267344514381/24730000000000000000000000 : ℝ)*base76 + (30754614028125803/85461934000000000000000000000 : ℝ)*base78 + hcertificate_margin
  linarith only [hsep,f.failure]

end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4
theorem wide_coarse_distinct_p020_b019 (p : ℝ) (hpa : (5 : ℝ) ≤ p) (hpb : p ≤ (41/8 : ℝ))
    (c : Fin 88) (hlo : 37 ≤ c.val) (hhi : c.val < 38)
    (hn63 : c ≠ 63) (hn87 : c ≠ 87)
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (4693/2500 : ℝ) (1059/625 : ℝ) (80273/100000 : ℝ) X (distinctOrders c) (distinctSigns c)) : False := by
  have hc : c=37 := by omega
  rcases hc with rfl
  · exact collision_c320037 p hpa (by linarith only [hpb]) X hX

end HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem solution (p : ℝ) (hpa : (5 : ℝ) ≤ p) (hpb : p ≤ (41/8 : ℝ))
    (c : Fin 88) (hlo : 37 ≤ c.val) (hhi : c.val < 38)
    (hn63 : c ≠ 63) (hn87 : c ≠ 87)
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (4693/2500 : ℝ) (1059/625 : ℝ) (80273/100000 : ℝ) X (distinctOrders c) (distinctSigns c)) : False := by
  exact HlawkaSchatten.DiagonalCutoff4.wide_coarse_distinct_p020_b019 p hpa hpb c hlo hhi hn63 hn87 X hX

#print axioms solution
