-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p028_positive87
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-29T02:22:09.243858+00:00
-- url     : https://prove2.me/submissions/0a2dc17e-ff7f-47fc-be06-ac5a0c1bc8d4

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
end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 40000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle HlawkaSchatten.DiagonalCutoff6
theorem collision_support_c328087_s0_0 (p : ℝ) (hpa : (91/16 : ℝ) ≤ p) (hpb : p ≤ (93/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-3705171/200000000 : ℝ)*x 0 + (680731233/1250000000 : ℝ)*x 1 + (2872176341/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (3705171/200000000 : ℝ)^93 ≤ (808790573571/100000000000000 : ℝ)^77 := by
    have hnat : (3705171 : ℕ)^93*100000000000000^77 ≤ 808790573571^77*200000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3705171 200000000 808790573571 100000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (680731233/1250000000 : ℝ)^93 ≤ (5999736522199/12500000000000 : ℝ)^77 := by
    have hnat : (680731233 : ℕ)^93*12500000000000^77 ≤ 5999736522199^77*1250000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      680731233 1250000000 5999736522199 12500000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2872176341/5000000000 : ℝ)^93 ≤ (51193317232799/100000000000000 : ℝ)^77 := by
    have hnat : (2872176341 : ℕ)^93*100000000000000^77 ≤ 51193317232799^77*5000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2872176341 5000000000 51193317232799 100000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (93/16 : ℝ)) 93 77 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-3705171/200000000 : ℝ), (680731233/1250000000 : ℝ), (2872176341/5000000000 : ℝ)] ![(808790573571/100000000000000 : ℝ), (5999736522199/12500000000000 : ℝ), (51193317232799/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-3705171/200000000 : ℝ)|^93 ≤ (808790573571/100000000000000 : ℝ)^77
        have hw : |(-3705171/200000000 : ℝ)|=(3705171/200000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(680731233/1250000000 : ℝ)|^93 ≤ (5999736522199/12500000000000 : ℝ)^77
        have hw : |(680731233/1250000000 : ℝ)|=(680731233/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2872176341/5000000000 : ℝ)|^93 ≤ (51193317232799/100000000000000 : ℝ)^77
        have hw : |(2872176341/5000000000 : ℝ)|=(2872176341/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c328087_s0_1 (p : ℝ) (hpa : (91/16 : ℝ) ≤ p) (hpb : p ≤ (93/16 : ℝ)) (x : Fin 3 → ℝ) :
    (2872176341/5000000000 : ℝ)*x 0 + (-3705171/200000000 : ℝ)*x 1 + (680731233/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2872176341/5000000000 : ℝ)^93 ≤ (51193317232799/100000000000000 : ℝ)^77 := by
    have hnat : (2872176341 : ℕ)^93*100000000000000^77 ≤ 51193317232799^77*5000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2872176341 5000000000 51193317232799 100000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3705171/200000000 : ℝ)^93 ≤ (808790573571/100000000000000 : ℝ)^77 := by
    have hnat : (3705171 : ℕ)^93*100000000000000^77 ≤ 808790573571^77*200000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3705171 200000000 808790573571 100000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (680731233/1250000000 : ℝ)^93 ≤ (5999736522199/12500000000000 : ℝ)^77 := by
    have hnat : (680731233 : ℕ)^93*12500000000000^77 ≤ 5999736522199^77*1250000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      680731233 1250000000 5999736522199 12500000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (93/16 : ℝ)) 93 77 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2872176341/5000000000 : ℝ), (-3705171/200000000 : ℝ), (680731233/1250000000 : ℝ)] ![(51193317232799/100000000000000 : ℝ), (808790573571/100000000000000 : ℝ), (5999736522199/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2872176341/5000000000 : ℝ)|^93 ≤ (51193317232799/100000000000000 : ℝ)^77
        have hw : |(2872176341/5000000000 : ℝ)|=(2872176341/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-3705171/200000000 : ℝ)|^93 ≤ (808790573571/100000000000000 : ℝ)^77
        have hw : |(-3705171/200000000 : ℝ)|=(3705171/200000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(680731233/1250000000 : ℝ)|^93 ≤ (5999736522199/12500000000000 : ℝ)^77
        have hw : |(680731233/1250000000 : ℝ)|=(680731233/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c328087_s0_2 (p : ℝ) (hpa : (91/16 : ℝ) ≤ p) (hpb : p ≤ (93/16 : ℝ)) (x : Fin 3 → ℝ) :
    (1089169973/2000000000 : ℝ)*x 0 + (2872176341/5000000000 : ℝ)*x 1 + (-3705171/200000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1089169973/2000000000 : ℝ)^93 ≤ (47997892188237/100000000000000 : ℝ)^77 := by
    have hnat : (1089169973 : ℕ)^93*100000000000000^77 ≤ 47997892188237^77*2000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1089169973 2000000000 47997892188237 100000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2872176341/5000000000 : ℝ)^93 ≤ (51193317232799/100000000000000 : ℝ)^77 := by
    have hnat : (2872176341 : ℕ)^93*100000000000000^77 ≤ 51193317232799^77*5000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2872176341 5000000000 51193317232799 100000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3705171/200000000 : ℝ)^93 ≤ (808790573571/100000000000000 : ℝ)^77 := by
    have hnat : (3705171 : ℕ)^93*100000000000000^77 ≤ 808790573571^77*200000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3705171 200000000 808790573571 100000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (93/16 : ℝ)) 93 77 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1089169973/2000000000 : ℝ), (2872176341/5000000000 : ℝ), (-3705171/200000000 : ℝ)] ![(47997892188237/100000000000000 : ℝ), (51193317232799/100000000000000 : ℝ), (808790573571/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1089169973/2000000000 : ℝ)|^93 ≤ (47997892188237/100000000000000 : ℝ)^77
        have hw : |(1089169973/2000000000 : ℝ)|=(1089169973/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2872176341/5000000000 : ℝ)|^93 ≤ (51193317232799/100000000000000 : ℝ)^77
        have hw : |(2872176341/5000000000 : ℝ)|=(2872176341/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-3705171/200000000 : ℝ)|^93 ≤ (808790573571/100000000000000 : ℝ)^77
        have hw : |(-3705171/200000000 : ℝ)|=(3705171/200000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c328087_s0_7 (p : ℝ) (hpa : (91/16 : ℝ) ≤ p) (hpb : p ≤ (93/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-155027543/1000000000 : ℝ)*x 0 + (1004798507/10000000000 : ℝ)*x 1 + (8591121547/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (155027543/1000000000 : ℝ)^93 ≤ (328875980717/3125000000000 : ℝ)^77 := by
    have hnat : (155027543 : ℕ)^93*3125000000000^77 ≤ 328875980717^77*1000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      155027543 1000000000 328875980717 3125000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1004798507/10000000000 : ℝ)^93 ≤ (3116655310407/50000000000000 : ℝ)^77 := by
    have hnat : (1004798507 : ℕ)^93*50000000000000^77 ≤ 3116655310407^77*10000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1004798507 10000000000 3116655310407 50000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (8591121547/10000000000 : ℝ)^93 ≤ (83242657978287/100000000000000 : ℝ)^77 := by
    have hnat : (8591121547 : ℕ)^93*100000000000000^77 ≤ 83242657978287^77*10000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      8591121547 10000000000 83242657978287 100000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (93/16 : ℝ)) 93 77 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-155027543/1000000000 : ℝ), (1004798507/10000000000 : ℝ), (8591121547/10000000000 : ℝ)] ![(328875980717/3125000000000 : ℝ), (3116655310407/50000000000000 : ℝ), (83242657978287/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-155027543/1000000000 : ℝ)|^93 ≤ (328875980717/3125000000000 : ℝ)^77
        have hw : |(-155027543/1000000000 : ℝ)|=(155027543/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1004798507/10000000000 : ℝ)|^93 ≤ (3116655310407/50000000000000 : ℝ)^77
        have hw : |(1004798507/10000000000 : ℝ)|=(1004798507/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(8591121547/10000000000 : ℝ)|^93 ≤ (83242657978287/100000000000000 : ℝ)^77
        have hw : |(8591121547/10000000000 : ℝ)|=(8591121547/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c328087_s0_8 (p : ℝ) (hpa : (91/16 : ℝ) ≤ p) (hpb : p ≤ (93/16 : ℝ)) (x : Fin 3 → ℝ) :
    (853907809/2000000000 : ℝ)*x 0 + (-31593413/1250000000 : ℝ)*x 1 + (1706387591/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (853907809/2000000000 : ℝ)^93 ≤ (715495711379/2000000000000 : ℝ)^77 := by
    have hnat : (853907809 : ℕ)^93*2000000000000^77 ≤ 715495711379^77*2000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      853907809 2000000000 715495711379 2000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (31593413/1250000000 : ℝ)^93 ≤ (588501052647/50000000000000 : ℝ)^77 := by
    have hnat : (31593413 : ℕ)^93*50000000000000^77 ≤ 588501052647^77*1250000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      31593413 1250000000 588501052647 50000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1706387591/2500000000 : ℝ)^93 ≤ (31524106155989/50000000000000 : ℝ)^77 := by
    have hnat : (1706387591 : ℕ)^93*50000000000000^77 ≤ 31524106155989^77*2500000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1706387591 2500000000 31524106155989 50000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (93/16 : ℝ)) 93 77 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(853907809/2000000000 : ℝ), (-31593413/1250000000 : ℝ), (1706387591/2500000000 : ℝ)] ![(715495711379/2000000000000 : ℝ), (588501052647/50000000000000 : ℝ), (31524106155989/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(853907809/2000000000 : ℝ)|^93 ≤ (715495711379/2000000000000 : ℝ)^77
        have hw : |(853907809/2000000000 : ℝ)|=(853907809/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-31593413/1250000000 : ℝ)|^93 ≤ (588501052647/50000000000000 : ℝ)^77
        have hw : |(-31593413/1250000000 : ℝ)|=(31593413/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1706387591/2500000000 : ℝ)|^93 ≤ (31524106155989/50000000000000 : ℝ)^77
        have hw : |(1706387591/2500000000 : ℝ)|=(1706387591/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c328087_s0_9 (p : ℝ) (hpa : (91/16 : ℝ) ≤ p) (hpb : p ≤ (93/16 : ℝ)) (x : Fin 3 → ℝ) :
    (2183527299/10000000000 : ℝ)*x 0 + (2165587857/2500000000 : ℝ)*x 1 + (-3536471/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2183527299/10000000000 : ℝ)^93 ≤ (7958128403701/50000000000000 : ℝ)^77 := by
    have hnat : (2183527299 : ℕ)^93*50000000000000^77 ≤ 7958128403701^77*10000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2183527299 10000000000 7958128403701 50000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2165587857/2500000000 : ℝ)^93 ≤ (21019240169249/25000000000000 : ℝ)^77 := by
    have hnat : (2165587857 : ℕ)^93*25000000000000^77 ≤ 21019240169249^77*2500000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2165587857 2500000000 21019240169249 25000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3536471/10000000000 : ℝ)^93 ≤ (6782500937/100000000000000 : ℝ)^77 := by
    have hnat : (3536471 : ℕ)^93*100000000000000^77 ≤ 6782500937^77*10000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3536471 10000000000 6782500937 100000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (93/16 : ℝ)) 93 77 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2183527299/10000000000 : ℝ), (2165587857/2500000000 : ℝ), (-3536471/10000000000 : ℝ)] ![(7958128403701/50000000000000 : ℝ), (21019240169249/25000000000000 : ℝ), (6782500937/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2183527299/10000000000 : ℝ)|^93 ≤ (7958128403701/50000000000000 : ℝ)^77
        have hw : |(2183527299/10000000000 : ℝ)|=(2183527299/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2165587857/2500000000 : ℝ)|^93 ≤ (21019240169249/25000000000000 : ℝ)^77
        have hw : |(2165587857/2500000000 : ℝ)|=(2165587857/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-3536471/10000000000 : ℝ)|^93 ≤ (6782500937/100000000000000 : ℝ)^77
        have hw : |(-3536471/10000000000 : ℝ)|=(3536471/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c328087_s0_13 (p : ℝ) (hpa : (91/16 : ℝ) ≤ p) (hpb : p ≤ (93/16 : ℝ)) (x : Fin 3 → ℝ) :
    (1009387761/5000000000 : ℝ)*x 0 + (7033144223/10000000000 : ℝ)*x 1 + (2654540597/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1009387761/5000000000 : ℝ)^93 ≤ (452418920809/3125000000000 : ℝ)^77 := by
    have hnat : (1009387761 : ℕ)^93*3125000000000^77 ≤ 452418920809^77*5000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1009387761 5000000000 452418920809 3125000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (7033144223/10000000000 : ℝ)^93 ≤ (16342872550037/25000000000000 : ℝ)^77 := by
    have hnat : (7033144223 : ℕ)^93*25000000000000^77 ≤ 16342872550037^77*10000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      7033144223 10000000000 16342872550037 25000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2654540597/10000000000 : ℝ)^93 ≤ (1259444020189/6250000000000 : ℝ)^77 := by
    have hnat : (2654540597 : ℕ)^93*6250000000000^77 ≤ 1259444020189^77*10000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2654540597 10000000000 1259444020189 6250000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (93/16 : ℝ)) 93 77 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1009387761/5000000000 : ℝ), (7033144223/10000000000 : ℝ), (2654540597/10000000000 : ℝ)] ![(452418920809/3125000000000 : ℝ), (16342872550037/25000000000000 : ℝ), (1259444020189/6250000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1009387761/5000000000 : ℝ)|^93 ≤ (452418920809/3125000000000 : ℝ)^77
        have hw : |(1009387761/5000000000 : ℝ)|=(1009387761/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(7033144223/10000000000 : ℝ)|^93 ≤ (16342872550037/25000000000000 : ℝ)^77
        have hw : |(7033144223/10000000000 : ℝ)|=(7033144223/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2654540597/10000000000 : ℝ)|^93 ≤ (1259444020189/6250000000000 : ℝ)^77
        have hw : |(2654540597/10000000000 : ℝ)|=(2654540597/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c328087_s0_14 (p : ℝ) (hpa : (91/16 : ℝ) ≤ p) (hpb : p ≤ (93/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-3536471/10000000000 : ℝ)*x 0 + (2183527299/10000000000 : ℝ)*x 1 + (2165587857/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (3536471/10000000000 : ℝ)^93 ≤ (6782500937/100000000000000 : ℝ)^77 := by
    have hnat : (3536471 : ℕ)^93*100000000000000^77 ≤ 6782500937^77*10000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3536471 10000000000 6782500937 100000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2183527299/10000000000 : ℝ)^93 ≤ (7958128403701/50000000000000 : ℝ)^77 := by
    have hnat : (2183527299 : ℕ)^93*50000000000000^77 ≤ 7958128403701^77*10000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2183527299 10000000000 7958128403701 50000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2165587857/2500000000 : ℝ)^93 ≤ (21019240169249/25000000000000 : ℝ)^77 := by
    have hnat : (2165587857 : ℕ)^93*25000000000000^77 ≤ 21019240169249^77*2500000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2165587857 2500000000 21019240169249 25000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (93/16 : ℝ)) 93 77 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-3536471/10000000000 : ℝ), (2183527299/10000000000 : ℝ), (2165587857/2500000000 : ℝ)] ![(6782500937/100000000000000 : ℝ), (7958128403701/50000000000000 : ℝ), (21019240169249/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-3536471/10000000000 : ℝ)|^93 ≤ (6782500937/100000000000000 : ℝ)^77
        have hw : |(-3536471/10000000000 : ℝ)|=(3536471/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2183527299/10000000000 : ℝ)|^93 ≤ (7958128403701/50000000000000 : ℝ)^77
        have hw : |(2183527299/10000000000 : ℝ)|=(2183527299/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2165587857/2500000000 : ℝ)|^93 ≤ (21019240169249/25000000000000 : ℝ)^77
        have hw : |(2165587857/2500000000 : ℝ)|=(2165587857/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c328087_s0_15 (p : ℝ) (hpa : (91/16 : ℝ) ≤ p) (hpb : p ≤ (93/16 : ℝ)) (x : Fin 3 → ℝ) :
    (8591121547/10000000000 : ℝ)*x 0 + (-155027543/1000000000 : ℝ)*x 1 + (1004798507/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (8591121547/10000000000 : ℝ)^93 ≤ (83242657978287/100000000000000 : ℝ)^77 := by
    have hnat : (8591121547 : ℕ)^93*100000000000000^77 ≤ 83242657978287^77*10000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      8591121547 10000000000 83242657978287 100000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (155027543/1000000000 : ℝ)^93 ≤ (328875980717/3125000000000 : ℝ)^77 := by
    have hnat : (155027543 : ℕ)^93*3125000000000^77 ≤ 328875980717^77*1000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      155027543 1000000000 328875980717 3125000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1004798507/10000000000 : ℝ)^93 ≤ (3116655310407/50000000000000 : ℝ)^77 := by
    have hnat : (1004798507 : ℕ)^93*50000000000000^77 ≤ 3116655310407^77*10000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1004798507 10000000000 3116655310407 50000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (93/16 : ℝ)) 93 77 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(8591121547/10000000000 : ℝ), (-155027543/1000000000 : ℝ), (1004798507/10000000000 : ℝ)] ![(83242657978287/100000000000000 : ℝ), (328875980717/3125000000000 : ℝ), (3116655310407/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(8591121547/10000000000 : ℝ)|^93 ≤ (83242657978287/100000000000000 : ℝ)^77
        have hw : |(8591121547/10000000000 : ℝ)|=(8591121547/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-155027543/1000000000 : ℝ)|^93 ≤ (328875980717/3125000000000 : ℝ)^77
        have hw : |(-155027543/1000000000 : ℝ)|=(155027543/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1004798507/10000000000 : ℝ)|^93 ≤ (3116655310407/50000000000000 : ℝ)^77
        have hw : |(1004798507/10000000000 : ℝ)|=(1004798507/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c328087_s0_16 (p : ℝ) (hpa : (91/16 : ℝ) ≤ p) (hpb : p ≤ (93/16 : ℝ)) (x : Fin 3 → ℝ) :
    (1706387591/2500000000 : ℝ)*x 0 + (853907809/2000000000 : ℝ)*x 1 + (-31593413/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1706387591/2500000000 : ℝ)^93 ≤ (31524106155989/50000000000000 : ℝ)^77 := by
    have hnat : (1706387591 : ℕ)^93*50000000000000^77 ≤ 31524106155989^77*2500000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1706387591 2500000000 31524106155989 50000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (853907809/2000000000 : ℝ)^93 ≤ (715495711379/2000000000000 : ℝ)^77 := by
    have hnat : (853907809 : ℕ)^93*2000000000000^77 ≤ 715495711379^77*2000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      853907809 2000000000 715495711379 2000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (31593413/1250000000 : ℝ)^93 ≤ (588501052647/50000000000000 : ℝ)^77 := by
    have hnat : (31593413 : ℕ)^93*50000000000000^77 ≤ 588501052647^77*1250000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      31593413 1250000000 588501052647 50000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (93/16 : ℝ)) 93 77 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1706387591/2500000000 : ℝ), (853907809/2000000000 : ℝ), (-31593413/1250000000 : ℝ)] ![(31524106155989/50000000000000 : ℝ), (715495711379/2000000000000 : ℝ), (588501052647/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1706387591/2500000000 : ℝ)|^93 ≤ (31524106155989/50000000000000 : ℝ)^77
        have hw : |(1706387591/2500000000 : ℝ)|=(1706387591/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(853907809/2000000000 : ℝ)|^93 ≤ (715495711379/2000000000000 : ℝ)^77
        have hw : |(853907809/2000000000 : ℝ)|=(853907809/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-31593413/1250000000 : ℝ)|^93 ≤ (588501052647/50000000000000 : ℝ)^77
        have hw : |(-31593413/1250000000 : ℝ)|=(31593413/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c328087_s0_20 (p : ℝ) (hpa : (91/16 : ℝ) ≤ p) (hpb : p ≤ (93/16 : ℝ)) (x : Fin 3 → ℝ) :
    (2654540597/10000000000 : ℝ)*x 0 + (1009387761/5000000000 : ℝ)*x 1 + (7033144223/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2654540597/10000000000 : ℝ)^93 ≤ (1259444020189/6250000000000 : ℝ)^77 := by
    have hnat : (2654540597 : ℕ)^93*6250000000000^77 ≤ 1259444020189^77*10000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2654540597 10000000000 1259444020189 6250000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1009387761/5000000000 : ℝ)^93 ≤ (452418920809/3125000000000 : ℝ)^77 := by
    have hnat : (1009387761 : ℕ)^93*3125000000000^77 ≤ 452418920809^77*5000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1009387761 5000000000 452418920809 3125000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (7033144223/10000000000 : ℝ)^93 ≤ (16342872550037/25000000000000 : ℝ)^77 := by
    have hnat : (7033144223 : ℕ)^93*25000000000000^77 ≤ 16342872550037^77*10000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      7033144223 10000000000 16342872550037 25000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (93/16 : ℝ)) 93 77 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2654540597/10000000000 : ℝ), (1009387761/5000000000 : ℝ), (7033144223/10000000000 : ℝ)] ![(1259444020189/6250000000000 : ℝ), (452418920809/3125000000000 : ℝ), (16342872550037/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2654540597/10000000000 : ℝ)|^93 ≤ (1259444020189/6250000000000 : ℝ)^77
        have hw : |(2654540597/10000000000 : ℝ)|=(2654540597/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1009387761/5000000000 : ℝ)|^93 ≤ (452418920809/3125000000000 : ℝ)^77
        have hw : |(1009387761/5000000000 : ℝ)|=(1009387761/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(7033144223/10000000000 : ℝ)|^93 ≤ (16342872550037/25000000000000 : ℝ)^77
        have hw : |(7033144223/10000000000 : ℝ)|=(7033144223/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c328087_s0_21 (p : ℝ) (hpa : (91/16 : ℝ) ≤ p) (hpb : p ≤ (93/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-31593413/1250000000 : ℝ)*x 0 + (1706387591/2500000000 : ℝ)*x 1 + (853907809/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (31593413/1250000000 : ℝ)^93 ≤ (588501052647/50000000000000 : ℝ)^77 := by
    have hnat : (31593413 : ℕ)^93*50000000000000^77 ≤ 588501052647^77*1250000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      31593413 1250000000 588501052647 50000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1706387591/2500000000 : ℝ)^93 ≤ (31524106155989/50000000000000 : ℝ)^77 := by
    have hnat : (1706387591 : ℕ)^93*50000000000000^77 ≤ 31524106155989^77*2500000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1706387591 2500000000 31524106155989 50000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (853907809/2000000000 : ℝ)^93 ≤ (715495711379/2000000000000 : ℝ)^77 := by
    have hnat : (853907809 : ℕ)^93*2000000000000^77 ≤ 715495711379^77*2000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      853907809 2000000000 715495711379 2000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (93/16 : ℝ)) 93 77 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-31593413/1250000000 : ℝ), (1706387591/2500000000 : ℝ), (853907809/2000000000 : ℝ)] ![(588501052647/50000000000000 : ℝ), (31524106155989/50000000000000 : ℝ), (715495711379/2000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-31593413/1250000000 : ℝ)|^93 ≤ (588501052647/50000000000000 : ℝ)^77
        have hw : |(-31593413/1250000000 : ℝ)|=(31593413/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1706387591/2500000000 : ℝ)|^93 ≤ (31524106155989/50000000000000 : ℝ)^77
        have hw : |(1706387591/2500000000 : ℝ)|=(1706387591/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(853907809/2000000000 : ℝ)|^93 ≤ (715495711379/2000000000000 : ℝ)^77
        have hw : |(853907809/2000000000 : ℝ)|=(853907809/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c328087_s0_22 (p : ℝ) (hpa : (91/16 : ℝ) ≤ p) (hpb : p ≤ (93/16 : ℝ)) (x : Fin 3 → ℝ) :
    (2165587857/2500000000 : ℝ)*x 0 + (-3536471/10000000000 : ℝ)*x 1 + (2183527299/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2165587857/2500000000 : ℝ)^93 ≤ (21019240169249/25000000000000 : ℝ)^77 := by
    have hnat : (2165587857 : ℕ)^93*25000000000000^77 ≤ 21019240169249^77*2500000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2165587857 2500000000 21019240169249 25000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3536471/10000000000 : ℝ)^93 ≤ (6782500937/100000000000000 : ℝ)^77 := by
    have hnat : (3536471 : ℕ)^93*100000000000000^77 ≤ 6782500937^77*10000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3536471 10000000000 6782500937 100000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2183527299/10000000000 : ℝ)^93 ≤ (7958128403701/50000000000000 : ℝ)^77 := by
    have hnat : (2183527299 : ℕ)^93*50000000000000^77 ≤ 7958128403701^77*10000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2183527299 10000000000 7958128403701 50000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (93/16 : ℝ)) 93 77 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2165587857/2500000000 : ℝ), (-3536471/10000000000 : ℝ), (2183527299/10000000000 : ℝ)] ![(21019240169249/25000000000000 : ℝ), (6782500937/100000000000000 : ℝ), (7958128403701/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2165587857/2500000000 : ℝ)|^93 ≤ (21019240169249/25000000000000 : ℝ)^77
        have hw : |(2165587857/2500000000 : ℝ)|=(2165587857/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-3536471/10000000000 : ℝ)|^93 ≤ (6782500937/100000000000000 : ℝ)^77
        have hw : |(-3536471/10000000000 : ℝ)|=(3536471/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2183527299/10000000000 : ℝ)|^93 ≤ (7958128403701/50000000000000 : ℝ)^77
        have hw : |(2183527299/10000000000 : ℝ)|=(2183527299/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c328087_s0_23 (p : ℝ) (hpa : (91/16 : ℝ) ≤ p) (hpb : p ≤ (93/16 : ℝ)) (x : Fin 3 → ℝ) :
    (1004798507/10000000000 : ℝ)*x 0 + (8591121547/10000000000 : ℝ)*x 1 + (-155027543/1000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1004798507/10000000000 : ℝ)^93 ≤ (3116655310407/50000000000000 : ℝ)^77 := by
    have hnat : (1004798507 : ℕ)^93*50000000000000^77 ≤ 3116655310407^77*10000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1004798507 10000000000 3116655310407 50000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (8591121547/10000000000 : ℝ)^93 ≤ (83242657978287/100000000000000 : ℝ)^77 := by
    have hnat : (8591121547 : ℕ)^93*100000000000000^77 ≤ 83242657978287^77*10000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      8591121547 10000000000 83242657978287 100000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (155027543/1000000000 : ℝ)^93 ≤ (328875980717/3125000000000 : ℝ)^77 := by
    have hnat : (155027543 : ℕ)^93*3125000000000^77 ≤ 328875980717^77*1000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      155027543 1000000000 328875980717 3125000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (93/16 : ℝ)) 93 77 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1004798507/10000000000 : ℝ), (8591121547/10000000000 : ℝ), (-155027543/1000000000 : ℝ)] ![(3116655310407/50000000000000 : ℝ), (83242657978287/100000000000000 : ℝ), (328875980717/3125000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1004798507/10000000000 : ℝ)|^93 ≤ (3116655310407/50000000000000 : ℝ)^77
        have hw : |(1004798507/10000000000 : ℝ)|=(1004798507/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(8591121547/10000000000 : ℝ)|^93 ≤ (83242657978287/100000000000000 : ℝ)^77
        have hw : |(8591121547/10000000000 : ℝ)|=(8591121547/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-155027543/1000000000 : ℝ)|^93 ≤ (328875980717/3125000000000 : ℝ)^77
        have hw : |(-155027543/1000000000 : ℝ)|=(155027543/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c328087_s0_27 (p : ℝ) (hpa : (91/16 : ℝ) ≤ p) (hpb : p ≤ (93/16 : ℝ)) (x : Fin 3 → ℝ) :
    (7033144223/10000000000 : ℝ)*x 0 + (2654540597/10000000000 : ℝ)*x 1 + (1009387761/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (7033144223/10000000000 : ℝ)^93 ≤ (16342872550037/25000000000000 : ℝ)^77 := by
    have hnat : (7033144223 : ℕ)^93*25000000000000^77 ≤ 16342872550037^77*10000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      7033144223 10000000000 16342872550037 25000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2654540597/10000000000 : ℝ)^93 ≤ (1259444020189/6250000000000 : ℝ)^77 := by
    have hnat : (2654540597 : ℕ)^93*6250000000000^77 ≤ 1259444020189^77*10000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2654540597 10000000000 1259444020189 6250000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1009387761/5000000000 : ℝ)^93 ≤ (452418920809/3125000000000 : ℝ)^77 := by
    have hnat : (1009387761 : ℕ)^93*3125000000000^77 ≤ 452418920809^77*5000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1009387761 5000000000 452418920809 3125000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (93/16 : ℝ)) 93 77 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(7033144223/10000000000 : ℝ), (2654540597/10000000000 : ℝ), (1009387761/5000000000 : ℝ)] ![(16342872550037/25000000000000 : ℝ), (1259444020189/6250000000000 : ℝ), (452418920809/3125000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(7033144223/10000000000 : ℝ)|^93 ≤ (16342872550037/25000000000000 : ℝ)^77
        have hw : |(7033144223/10000000000 : ℝ)|=(7033144223/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2654540597/10000000000 : ℝ)|^93 ≤ (1259444020189/6250000000000 : ℝ)^77
        have hw : |(2654540597/10000000000 : ℝ)|=(2654540597/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1009387761/5000000000 : ℝ)|^93 ≤ (452418920809/3125000000000 : ℝ)^77
        have hw : |(1009387761/5000000000 : ℝ)|=(1009387761/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c328087_s1_0 (p : ℝ) (hpa : (91/16 : ℝ) ≤ p) (hpb : p ≤ (93/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-251210537/2500000000 : ℝ)*x 0 + (5338976611/10000000000 : ℝ)*x 1 + (2671434239/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (251210537/2500000000 : ℝ)^93 ≤ (3116818803221/50000000000000 : ℝ)^77 := by
    have hnat : (251210537 : ℕ)^93*50000000000000^77 ≤ 3116818803221^77*2500000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      251210537 2500000000 3116818803221 50000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5338976611/10000000000 : ℝ)^93 ≤ (9372510030447/20000000000000 : ℝ)^77 := by
    have hnat : (5338976611 : ℕ)^93*20000000000000^77 ≤ 9372510030447^77*10000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5338976611 10000000000 9372510030447 20000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2671434239/5000000000 : ℝ)^93 ≤ (4690381222091/10000000000000 : ℝ)^77 := by
    have hnat : (2671434239 : ℕ)^93*10000000000000^77 ≤ 4690381222091^77*5000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2671434239 5000000000 4690381222091 10000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (93/16 : ℝ)) 93 77 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-251210537/2500000000 : ℝ), (5338976611/10000000000 : ℝ), (2671434239/5000000000 : ℝ)] ![(3116818803221/50000000000000 : ℝ), (9372510030447/20000000000000 : ℝ), (4690381222091/10000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-251210537/2500000000 : ℝ)|^93 ≤ (3116818803221/50000000000000 : ℝ)^77
        have hw : |(-251210537/2500000000 : ℝ)|=(251210537/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5338976611/10000000000 : ℝ)|^93 ≤ (9372510030447/20000000000000 : ℝ)^77
        have hw : |(5338976611/10000000000 : ℝ)|=(5338976611/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2671434239/5000000000 : ℝ)|^93 ≤ (4690381222091/10000000000000 : ℝ)^77
        have hw : |(2671434239/5000000000 : ℝ)|=(2671434239/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c328087_s1_1 (p : ℝ) (hpa : (91/16 : ℝ) ≤ p) (hpb : p ≤ (93/16 : ℝ)) (x : Fin 3 → ℝ) :
    (1335717601/2500000000 : ℝ)*x 0 + (-12560517/125000000 : ℝ)*x 1 + (2669487621/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1335717601/2500000000 : ℝ)^93 ≤ (23451916321077/50000000000000 : ℝ)^77 := by
    have hnat : (1335717601 : ℕ)^93*50000000000000^77 ≤ 23451916321077^77*2500000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1335717601 2500000000 23451916321077 50000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (12560517/125000000 : ℝ)^93 ≤ (1558407925557/25000000000000 : ℝ)^77 := by
    have hnat : (12560517 : ℕ)^93*25000000000000^77 ≤ 1558407925557^77*125000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      12560517 125000000 1558407925557 25000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2669487621/5000000000 : ℝ)^93 ≤ (46862535639023/100000000000000 : ℝ)^77 := by
    have hnat : (2669487621 : ℕ)^93*100000000000000^77 ≤ 46862535639023^77*5000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2669487621 5000000000 46862535639023 100000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (93/16 : ℝ)) 93 77 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1335717601/2500000000 : ℝ), (-12560517/125000000 : ℝ), (2669487621/5000000000 : ℝ)] ![(23451916321077/50000000000000 : ℝ), (1558407925557/25000000000000 : ℝ), (46862535639023/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1335717601/2500000000 : ℝ)|^93 ≤ (23451916321077/50000000000000 : ℝ)^77
        have hw : |(1335717601/2500000000 : ℝ)|=(1335717601/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-12560517/125000000 : ℝ)|^93 ≤ (1558407925557/25000000000000 : ℝ)^77
        have hw : |(-12560517/125000000 : ℝ)|=(12560517/125000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2669487621/5000000000 : ℝ)|^93 ≤ (46862535639023/100000000000000 : ℝ)^77
        have hw : |(2669487621/5000000000 : ℝ)|=(2669487621/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c328087_s1_2 (p : ℝ) (hpa : (91/16 : ℝ) ≤ p) (hpb : p ≤ (93/16 : ℝ)) (x : Fin 3 → ℝ) :
    (5338974049/10000000000 : ℝ)*x 0 + (2671435453/5000000000 : ℝ)*x 1 + (-502421169/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5338974049/10000000000 : ℝ)^93 ≤ (11715630747911/25000000000000 : ℝ)^77 := by
    have hnat : (5338974049 : ℕ)^93*25000000000000^77 ≤ 11715630747911^77*10000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5338974049 10000000000 11715630747911 25000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2671435453/5000000000 : ℝ)^93 ≤ (1876153518593/4000000000000 : ℝ)^77 := by
    have hnat : (2671435453 : ℕ)^93*4000000000000^77 ≤ 1876153518593^77*5000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2671435453 5000000000 1876153518593 4000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (502421169/5000000000 : ℝ)^93 ≤ (6233639030047/100000000000000 : ℝ)^77 := by
    have hnat : (502421169 : ℕ)^93*100000000000000^77 ≤ 6233639030047^77*5000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      502421169 5000000000 6233639030047 100000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (93/16 : ℝ)) 93 77 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5338974049/10000000000 : ℝ), (2671435453/5000000000 : ℝ), (-502421169/5000000000 : ℝ)] ![(11715630747911/25000000000000 : ℝ), (1876153518593/4000000000000 : ℝ), (6233639030047/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5338974049/10000000000 : ℝ)|^93 ≤ (11715630747911/25000000000000 : ℝ)^77
        have hw : |(5338974049/10000000000 : ℝ)|=(5338974049/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2671435453/5000000000 : ℝ)|^93 ≤ (1876153518593/4000000000000 : ℝ)^77
        have hw : |(2671435453/5000000000 : ℝ)|=(2671435453/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-502421169/5000000000 : ℝ)|^93 ≤ (6233639030047/100000000000000 : ℝ)^77
        have hw : |(-502421169/5000000000 : ℝ)|=(502421169/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c328087_s1_7 (p : ℝ) (hpa : (91/16 : ℝ) ≤ p) (hpb : p ≤ (93/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-58284703/625000000 : ℝ)*x 0 + (4497963389/10000000000 : ℝ)*x 1 + (3103076783/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (58284703/625000000 : ℝ)^93 ≤ (1139228838947/20000000000000 : ℝ)^77 := by
    have hnat : (58284703 : ℕ)^93*20000000000000^77 ≤ 1139228838947^77*625000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      58284703 625000000 1139228838947 20000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4497963389/10000000000 : ℝ)^93 ≤ (9524788394027/25000000000000 : ℝ)^77 := by
    have hnat : (4497963389 : ℕ)^93*25000000000000^77 ≤ 9524788394027^77*10000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4497963389 10000000000 9524788394027 25000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3103076783/5000000000 : ℝ)^93 ≤ (28102351107223/50000000000000 : ℝ)^77 := by
    have hnat : (3103076783 : ℕ)^93*50000000000000^77 ≤ 28102351107223^77*5000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3103076783 5000000000 28102351107223 50000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (93/16 : ℝ)) 93 77 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-58284703/625000000 : ℝ), (4497963389/10000000000 : ℝ), (3103076783/5000000000 : ℝ)] ![(1139228838947/20000000000000 : ℝ), (9524788394027/25000000000000 : ℝ), (28102351107223/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-58284703/625000000 : ℝ)|^93 ≤ (1139228838947/20000000000000 : ℝ)^77
        have hw : |(-58284703/625000000 : ℝ)|=(58284703/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4497963389/10000000000 : ℝ)|^93 ≤ (9524788394027/25000000000000 : ℝ)^77
        have hw : |(4497963389/10000000000 : ℝ)|=(4497963389/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(3103076783/5000000000 : ℝ)|^93 ≤ (28102351107223/50000000000000 : ℝ)^77
        have hw : |(3103076783/5000000000 : ℝ)|=(3103076783/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c328087_s1_8 (p : ℝ) (hpa : (91/16 : ℝ) ≤ p) (hpb : p ≤ (93/16 : ℝ)) (x : Fin 3 → ℝ) :
    (5629670843/10000000000 : ℝ)*x 0 + (-233446651/10000000000 : ℝ)*x 1 + (2768468189/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5629670843/10000000000 : ℝ)^93 ≤ (49961482367413/100000000000000 : ℝ)^77 := by
    have hnat : (5629670843 : ℕ)^93*100000000000000^77 ≤ 49961482367413^77*10000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5629670843 10000000000 49961482367413 100000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (233446651/10000000000 : ℝ)^93 ≤ (534662544597/50000000000000 : ℝ)^77 := by
    have hnat : (233446651 : ℕ)^93*50000000000000^77 ≤ 534662544597^77*10000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      233446651 10000000000 534662544597 50000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2768468189/5000000000 : ℝ)^93 ≤ (9793838505177/20000000000000 : ℝ)^77 := by
    have hnat : (2768468189 : ℕ)^93*20000000000000^77 ≤ 9793838505177^77*5000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2768468189 5000000000 9793838505177 20000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (93/16 : ℝ)) 93 77 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5629670843/10000000000 : ℝ), (-233446651/10000000000 : ℝ), (2768468189/5000000000 : ℝ)] ![(49961482367413/100000000000000 : ℝ), (534662544597/50000000000000 : ℝ), (9793838505177/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5629670843/10000000000 : ℝ)|^93 ≤ (49961482367413/100000000000000 : ℝ)^77
        have hw : |(5629670843/10000000000 : ℝ)|=(5629670843/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-233446651/10000000000 : ℝ)|^93 ≤ (534662544597/50000000000000 : ℝ)^77
        have hw : |(-233446651/10000000000 : ℝ)|=(233446651/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2768468189/5000000000 : ℝ)|^93 ≤ (9793838505177/20000000000000 : ℝ)^77
        have hw : |(2768468189/5000000000 : ℝ)|=(2768468189/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c328087_s1_9 (p : ℝ) (hpa : (91/16 : ℝ) ≤ p) (hpb : p ≤ (93/16 : ℝ)) (x : Fin 3 → ℝ) :
    (870581069/2000000000 : ℝ)*x 0 + (3388594891/5000000000 : ℝ)*x 1 + (-39386901/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (870581069/2000000000 : ℝ)^93 ≤ (9155042598641/25000000000000 : ℝ)^77 := by
    have hnat : (870581069 : ℕ)^93*25000000000000^77 ≤ 9155042598641^77*2000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      870581069 2000000000 9155042598641 25000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3388594891/5000000000 : ℝ)^93 ≤ (15627269047881/25000000000000 : ℝ)^77 := by
    have hnat : (3388594891 : ℕ)^93*25000000000000^77 ≤ 15627269047881^77*5000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3388594891 5000000000 15627269047881 25000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (39386901/2000000000 : ℝ)^93 ≤ (870753402371/100000000000000 : ℝ)^77 := by
    have hnat : (39386901 : ℕ)^93*100000000000000^77 ≤ 870753402371^77*2000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      39386901 2000000000 870753402371 100000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (93/16 : ℝ)) 93 77 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(870581069/2000000000 : ℝ), (3388594891/5000000000 : ℝ), (-39386901/2000000000 : ℝ)] ![(9155042598641/25000000000000 : ℝ), (15627269047881/25000000000000 : ℝ), (870753402371/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(870581069/2000000000 : ℝ)|^93 ≤ (9155042598641/25000000000000 : ℝ)^77
        have hw : |(870581069/2000000000 : ℝ)|=(870581069/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3388594891/5000000000 : ℝ)|^93 ≤ (15627269047881/25000000000000 : ℝ)^77
        have hw : |(3388594891/5000000000 : ℝ)|=(3388594891/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-39386901/2000000000 : ℝ)|^93 ≤ (870753402371/100000000000000 : ℝ)^77
        have hw : |(-39386901/2000000000 : ℝ)|=(39386901/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c328087_s1_13 (p : ℝ) (hpa : (91/16 : ℝ) ≤ p) (hpb : p ≤ (93/16 : ℝ)) (x : Fin 3 → ℝ) :
    (3563337679/10000000000 : ℝ)*x 0 + (1240507779/2500000000 : ℝ)*x 1 + (1760644279/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (3563337679/10000000000 : ℝ)^93 ≤ (14378260805607/50000000000000 : ℝ)^77 := by
    have hnat : (3563337679 : ℕ)^93*50000000000000^77 ≤ 14378260805607^77*10000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3563337679 10000000000 14378260805607 50000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1240507779/2500000000 : ℝ)^93 ≤ (21448153037797/50000000000000 : ℝ)^77 := by
    have hnat : (1240507779 : ℕ)^93*50000000000000^77 ≤ 21448153037797^77*2500000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1240507779 2500000000 21448153037797 50000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1760644279/5000000000 : ℝ)^93 ≤ (7086793074743/25000000000000 : ℝ)^77 := by
    have hnat : (1760644279 : ℕ)^93*25000000000000^77 ≤ 7086793074743^77*5000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1760644279 5000000000 7086793074743 25000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (93/16 : ℝ)) 93 77 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(3563337679/10000000000 : ℝ), (1240507779/2500000000 : ℝ), (1760644279/5000000000 : ℝ)] ![(14378260805607/50000000000000 : ℝ), (21448153037797/50000000000000 : ℝ), (7086793074743/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(3563337679/10000000000 : ℝ)|^93 ≤ (14378260805607/50000000000000 : ℝ)^77
        have hw : |(3563337679/10000000000 : ℝ)|=(3563337679/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1240507779/2500000000 : ℝ)|^93 ≤ (21448153037797/50000000000000 : ℝ)^77
        have hw : |(1240507779/2500000000 : ℝ)|=(1240507779/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1760644279/5000000000 : ℝ)|^93 ≤ (7086793074743/25000000000000 : ℝ)^77
        have hw : |(1760644279/5000000000 : ℝ)|=(1760644279/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c328087_s1_14 (p : ℝ) (hpa : (91/16 : ℝ) ≤ p) (hpb : p ≤ (93/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-39386901/2000000000 : ℝ)*x 0 + (870581069/2000000000 : ℝ)*x 1 + (3388594891/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (39386901/2000000000 : ℝ)^93 ≤ (870753402371/100000000000000 : ℝ)^77 := by
    have hnat : (39386901 : ℕ)^93*100000000000000^77 ≤ 870753402371^77*2000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      39386901 2000000000 870753402371 100000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (870581069/2000000000 : ℝ)^93 ≤ (9155042598641/25000000000000 : ℝ)^77 := by
    have hnat : (870581069 : ℕ)^93*25000000000000^77 ≤ 9155042598641^77*2000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      870581069 2000000000 9155042598641 25000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3388594891/5000000000 : ℝ)^93 ≤ (15627269047881/25000000000000 : ℝ)^77 := by
    have hnat : (3388594891 : ℕ)^93*25000000000000^77 ≤ 15627269047881^77*5000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3388594891 5000000000 15627269047881 25000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (93/16 : ℝ)) 93 77 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-39386901/2000000000 : ℝ), (870581069/2000000000 : ℝ), (3388594891/5000000000 : ℝ)] ![(870753402371/100000000000000 : ℝ), (9155042598641/25000000000000 : ℝ), (15627269047881/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-39386901/2000000000 : ℝ)|^93 ≤ (870753402371/100000000000000 : ℝ)^77
        have hw : |(-39386901/2000000000 : ℝ)|=(39386901/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(870581069/2000000000 : ℝ)|^93 ≤ (9155042598641/25000000000000 : ℝ)^77
        have hw : |(870581069/2000000000 : ℝ)|=(870581069/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(3388594891/5000000000 : ℝ)|^93 ≤ (15627269047881/25000000000000 : ℝ)^77
        have hw : |(3388594891/5000000000 : ℝ)|=(3388594891/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c328087_s1_15 (p : ℝ) (hpa : (91/16 : ℝ) ≤ p) (hpb : p ≤ (93/16 : ℝ)) (x : Fin 3 → ℝ) :
    (3103076783/5000000000 : ℝ)*x 0 + (-58284703/625000000 : ℝ)*x 1 + (4497963389/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (3103076783/5000000000 : ℝ)^93 ≤ (28102351107223/50000000000000 : ℝ)^77 := by
    have hnat : (3103076783 : ℕ)^93*50000000000000^77 ≤ 28102351107223^77*5000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3103076783 5000000000 28102351107223 50000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (58284703/625000000 : ℝ)^93 ≤ (1139228838947/20000000000000 : ℝ)^77 := by
    have hnat : (58284703 : ℕ)^93*20000000000000^77 ≤ 1139228838947^77*625000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      58284703 625000000 1139228838947 20000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4497963389/10000000000 : ℝ)^93 ≤ (9524788394027/25000000000000 : ℝ)^77 := by
    have hnat : (4497963389 : ℕ)^93*25000000000000^77 ≤ 9524788394027^77*10000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4497963389 10000000000 9524788394027 25000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (93/16 : ℝ)) 93 77 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(3103076783/5000000000 : ℝ), (-58284703/625000000 : ℝ), (4497963389/10000000000 : ℝ)] ![(28102351107223/50000000000000 : ℝ), (1139228838947/20000000000000 : ℝ), (9524788394027/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(3103076783/5000000000 : ℝ)|^93 ≤ (28102351107223/50000000000000 : ℝ)^77
        have hw : |(3103076783/5000000000 : ℝ)|=(3103076783/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-58284703/625000000 : ℝ)|^93 ≤ (1139228838947/20000000000000 : ℝ)^77
        have hw : |(-58284703/625000000 : ℝ)|=(58284703/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4497963389/10000000000 : ℝ)|^93 ≤ (9524788394027/25000000000000 : ℝ)^77
        have hw : |(4497963389/10000000000 : ℝ)|=(4497963389/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c328087_s1_16 (p : ℝ) (hpa : (91/16 : ℝ) ≤ p) (hpb : p ≤ (93/16 : ℝ)) (x : Fin 3 → ℝ) :
    (2768468189/5000000000 : ℝ)*x 0 + (5629670843/10000000000 : ℝ)*x 1 + (-233446651/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2768468189/5000000000 : ℝ)^93 ≤ (9793838505177/20000000000000 : ℝ)^77 := by
    have hnat : (2768468189 : ℕ)^93*20000000000000^77 ≤ 9793838505177^77*5000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2768468189 5000000000 9793838505177 20000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5629670843/10000000000 : ℝ)^93 ≤ (49961482367413/100000000000000 : ℝ)^77 := by
    have hnat : (5629670843 : ℕ)^93*100000000000000^77 ≤ 49961482367413^77*10000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5629670843 10000000000 49961482367413 100000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (233446651/10000000000 : ℝ)^93 ≤ (534662544597/50000000000000 : ℝ)^77 := by
    have hnat : (233446651 : ℕ)^93*50000000000000^77 ≤ 534662544597^77*10000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      233446651 10000000000 534662544597 50000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (93/16 : ℝ)) 93 77 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2768468189/5000000000 : ℝ), (5629670843/10000000000 : ℝ), (-233446651/10000000000 : ℝ)] ![(9793838505177/20000000000000 : ℝ), (49961482367413/100000000000000 : ℝ), (534662544597/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2768468189/5000000000 : ℝ)|^93 ≤ (9793838505177/20000000000000 : ℝ)^77
        have hw : |(2768468189/5000000000 : ℝ)|=(2768468189/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5629670843/10000000000 : ℝ)|^93 ≤ (49961482367413/100000000000000 : ℝ)^77
        have hw : |(5629670843/10000000000 : ℝ)|=(5629670843/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-233446651/10000000000 : ℝ)|^93 ≤ (534662544597/50000000000000 : ℝ)^77
        have hw : |(-233446651/10000000000 : ℝ)|=(233446651/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c328087_s1_20 (p : ℝ) (hpa : (91/16 : ℝ) ≤ p) (hpb : p ≤ (93/16 : ℝ)) (x : Fin 3 → ℝ) :
    (1760644279/5000000000 : ℝ)*x 0 + (3563337679/10000000000 : ℝ)*x 1 + (1240507779/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1760644279/5000000000 : ℝ)^93 ≤ (7086793074743/25000000000000 : ℝ)^77 := by
    have hnat : (1760644279 : ℕ)^93*25000000000000^77 ≤ 7086793074743^77*5000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1760644279 5000000000 7086793074743 25000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3563337679/10000000000 : ℝ)^93 ≤ (14378260805607/50000000000000 : ℝ)^77 := by
    have hnat : (3563337679 : ℕ)^93*50000000000000^77 ≤ 14378260805607^77*10000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3563337679 10000000000 14378260805607 50000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1240507779/2500000000 : ℝ)^93 ≤ (21448153037797/50000000000000 : ℝ)^77 := by
    have hnat : (1240507779 : ℕ)^93*50000000000000^77 ≤ 21448153037797^77*2500000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1240507779 2500000000 21448153037797 50000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (93/16 : ℝ)) 93 77 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1760644279/5000000000 : ℝ), (3563337679/10000000000 : ℝ), (1240507779/2500000000 : ℝ)] ![(7086793074743/25000000000000 : ℝ), (14378260805607/50000000000000 : ℝ), (21448153037797/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1760644279/5000000000 : ℝ)|^93 ≤ (7086793074743/25000000000000 : ℝ)^77
        have hw : |(1760644279/5000000000 : ℝ)|=(1760644279/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3563337679/10000000000 : ℝ)|^93 ≤ (14378260805607/50000000000000 : ℝ)^77
        have hw : |(3563337679/10000000000 : ℝ)|=(3563337679/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1240507779/2500000000 : ℝ)|^93 ≤ (21448153037797/50000000000000 : ℝ)^77
        have hw : |(1240507779/2500000000 : ℝ)|=(1240507779/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c328087_s1_21 (p : ℝ) (hpa : (91/16 : ℝ) ≤ p) (hpb : p ≤ (93/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-233446651/10000000000 : ℝ)*x 0 + (2768468189/5000000000 : ℝ)*x 1 + (5629670843/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (233446651/10000000000 : ℝ)^93 ≤ (534662544597/50000000000000 : ℝ)^77 := by
    have hnat : (233446651 : ℕ)^93*50000000000000^77 ≤ 534662544597^77*10000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      233446651 10000000000 534662544597 50000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2768468189/5000000000 : ℝ)^93 ≤ (9793838505177/20000000000000 : ℝ)^77 := by
    have hnat : (2768468189 : ℕ)^93*20000000000000^77 ≤ 9793838505177^77*5000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2768468189 5000000000 9793838505177 20000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5629670843/10000000000 : ℝ)^93 ≤ (49961482367413/100000000000000 : ℝ)^77 := by
    have hnat : (5629670843 : ℕ)^93*100000000000000^77 ≤ 49961482367413^77*10000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5629670843 10000000000 49961482367413 100000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (93/16 : ℝ)) 93 77 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-233446651/10000000000 : ℝ), (2768468189/5000000000 : ℝ), (5629670843/10000000000 : ℝ)] ![(534662544597/50000000000000 : ℝ), (9793838505177/20000000000000 : ℝ), (49961482367413/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-233446651/10000000000 : ℝ)|^93 ≤ (534662544597/50000000000000 : ℝ)^77
        have hw : |(-233446651/10000000000 : ℝ)|=(233446651/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2768468189/5000000000 : ℝ)|^93 ≤ (9793838505177/20000000000000 : ℝ)^77
        have hw : |(2768468189/5000000000 : ℝ)|=(2768468189/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5629670843/10000000000 : ℝ)|^93 ≤ (49961482367413/100000000000000 : ℝ)^77
        have hw : |(5629670843/10000000000 : ℝ)|=(5629670843/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c328087_s1_22 (p : ℝ) (hpa : (91/16 : ℝ) ≤ p) (hpb : p ≤ (93/16 : ℝ)) (x : Fin 3 → ℝ) :
    (3388594891/5000000000 : ℝ)*x 0 + (-39386901/2000000000 : ℝ)*x 1 + (870581069/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (3388594891/5000000000 : ℝ)^93 ≤ (15627269047881/25000000000000 : ℝ)^77 := by
    have hnat : (3388594891 : ℕ)^93*25000000000000^77 ≤ 15627269047881^77*5000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3388594891 5000000000 15627269047881 25000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (39386901/2000000000 : ℝ)^93 ≤ (870753402371/100000000000000 : ℝ)^77 := by
    have hnat : (39386901 : ℕ)^93*100000000000000^77 ≤ 870753402371^77*2000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      39386901 2000000000 870753402371 100000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (870581069/2000000000 : ℝ)^93 ≤ (9155042598641/25000000000000 : ℝ)^77 := by
    have hnat : (870581069 : ℕ)^93*25000000000000^77 ≤ 9155042598641^77*2000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      870581069 2000000000 9155042598641 25000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (93/16 : ℝ)) 93 77 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(3388594891/5000000000 : ℝ), (-39386901/2000000000 : ℝ), (870581069/2000000000 : ℝ)] ![(15627269047881/25000000000000 : ℝ), (870753402371/100000000000000 : ℝ), (9155042598641/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(3388594891/5000000000 : ℝ)|^93 ≤ (15627269047881/25000000000000 : ℝ)^77
        have hw : |(3388594891/5000000000 : ℝ)|=(3388594891/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-39386901/2000000000 : ℝ)|^93 ≤ (870753402371/100000000000000 : ℝ)^77
        have hw : |(-39386901/2000000000 : ℝ)|=(39386901/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(870581069/2000000000 : ℝ)|^93 ≤ (9155042598641/25000000000000 : ℝ)^77
        have hw : |(870581069/2000000000 : ℝ)|=(870581069/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c328087_s1_23 (p : ℝ) (hpa : (91/16 : ℝ) ≤ p) (hpb : p ≤ (93/16 : ℝ)) (x : Fin 3 → ℝ) :
    (4497963389/10000000000 : ℝ)*x 0 + (3103076783/5000000000 : ℝ)*x 1 + (-58284703/625000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4497963389/10000000000 : ℝ)^93 ≤ (9524788394027/25000000000000 : ℝ)^77 := by
    have hnat : (4497963389 : ℕ)^93*25000000000000^77 ≤ 9524788394027^77*10000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4497963389 10000000000 9524788394027 25000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3103076783/5000000000 : ℝ)^93 ≤ (28102351107223/50000000000000 : ℝ)^77 := by
    have hnat : (3103076783 : ℕ)^93*50000000000000^77 ≤ 28102351107223^77*5000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3103076783 5000000000 28102351107223 50000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (58284703/625000000 : ℝ)^93 ≤ (1139228838947/20000000000000 : ℝ)^77 := by
    have hnat : (58284703 : ℕ)^93*20000000000000^77 ≤ 1139228838947^77*625000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      58284703 625000000 1139228838947 20000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (93/16 : ℝ)) 93 77 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4497963389/10000000000 : ℝ), (3103076783/5000000000 : ℝ), (-58284703/625000000 : ℝ)] ![(9524788394027/25000000000000 : ℝ), (28102351107223/50000000000000 : ℝ), (1139228838947/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4497963389/10000000000 : ℝ)|^93 ≤ (9524788394027/25000000000000 : ℝ)^77
        have hw : |(4497963389/10000000000 : ℝ)|=(4497963389/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3103076783/5000000000 : ℝ)|^93 ≤ (28102351107223/50000000000000 : ℝ)^77
        have hw : |(3103076783/5000000000 : ℝ)|=(3103076783/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-58284703/625000000 : ℝ)|^93 ≤ (1139228838947/20000000000000 : ℝ)^77
        have hw : |(-58284703/625000000 : ℝ)|=(58284703/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c328087_s1_27 (p : ℝ) (hpa : (91/16 : ℝ) ≤ p) (hpb : p ≤ (93/16 : ℝ)) (x : Fin 3 → ℝ) :
    (1240507779/2500000000 : ℝ)*x 0 + (1760644279/5000000000 : ℝ)*x 1 + (3563337679/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1240507779/2500000000 : ℝ)^93 ≤ (21448153037797/50000000000000 : ℝ)^77 := by
    have hnat : (1240507779 : ℕ)^93*50000000000000^77 ≤ 21448153037797^77*2500000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1240507779 2500000000 21448153037797 50000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1760644279/5000000000 : ℝ)^93 ≤ (7086793074743/25000000000000 : ℝ)^77 := by
    have hnat : (1760644279 : ℕ)^93*25000000000000^77 ≤ 7086793074743^77*5000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1760644279 5000000000 7086793074743 25000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3563337679/10000000000 : ℝ)^93 ≤ (14378260805607/50000000000000 : ℝ)^77 := by
    have hnat : (3563337679 : ℕ)^93*50000000000000^77 ≤ 14378260805607^77*10000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3563337679 10000000000 14378260805607 50000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (93/16 : ℝ)) 93 77 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1240507779/2500000000 : ℝ), (1760644279/5000000000 : ℝ), (3563337679/10000000000 : ℝ)] ![(21448153037797/50000000000000 : ℝ), (7086793074743/25000000000000 : ℝ), (14378260805607/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1240507779/2500000000 : ℝ)|^93 ≤ (21448153037797/50000000000000 : ℝ)^77
        have hw : |(1240507779/2500000000 : ℝ)|=(1240507779/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1760644279/5000000000 : ℝ)|^93 ≤ (7086793074743/25000000000000 : ℝ)^77
        have hw : |(1760644279/5000000000 : ℝ)|=(1760644279/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(3563337679/10000000000 : ℝ)|^93 ≤ (14378260805607/50000000000000 : ℝ)^77
        have hw : |(3563337679/10000000000 : ℝ)|=(3563337679/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_c328087 (p : ℝ) (hpa : (91/16 : ℝ) ≤ p) (hpb : p ≤ (93/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (8679/4000 : ℝ) (80697/50000 : ℝ) (82433/100000 : ℝ) X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, true, true]]) : (0 : ℝ) ≤ ((607/2000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(607/2000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((607/2000 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(607/2000 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(607/2000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(607/2000 : ℝ)*X 1 2) := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : RawLinearData _ _ X N P T := raw_linear_data (by linarith : (1 : ℝ) ≤ p) X hX.raw
  have bounds := raw_linear_data_bounds f (by norm_num)
  have main0 : (82433/100000 : ℝ)*P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.main 0
    change (82433/100000 : ℝ)*P 0 ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order0 : 0 ≤ ((1 : ℝ)*(X 1 2+X 2 2)) ∧ ((1 : ℝ)*(X 1 2+X 2 2)) ≤ ((1 : ℝ)*(X 1 1+X 2 1)) ∧ ((1 : ℝ)*(X 1 1+X 2 1)) ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.ordered 0
    change 0 ≤ ((1 : ℝ)*pair X 0 2) ∧ ((1 : ℝ)*pair X 0 2) ≤ ((1 : ℝ)*pair X 0 1) ∧ ((1 : ℝ)*pair X 0 1) ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main1 : (82433/100000 : ℝ)*P 1 ≤ ((1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.main 1
    change (82433/100000 : ℝ)*P 1 ≤ ((1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order1 : 0 ≤ ((1 : ℝ)*(X 0 0+X 2 0)) ∧ ((1 : ℝ)*(X 0 0+X 2 0)) ≤ ((1 : ℝ)*(X 0 2+X 2 2)) ∧ ((1 : ℝ)*(X 0 2+X 2 2)) ≤ ((1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.ordered 1
    change 0 ≤ ((1 : ℝ)*pair X 1 0) ∧ ((1 : ℝ)*pair X 1 0) ≤ ((1 : ℝ)*pair X 1 2) ∧ ((1 : ℝ)*pair X 1 2) ≤ ((1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main2 : (82433/100000 : ℝ)*P 2 ≤ ((1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.main 2
    change (82433/100000 : ℝ)*P 2 ≤ ((1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order2 : 0 ≤ ((1 : ℝ)*(X 0 1+X 1 1)) ∧ ((1 : ℝ)*(X 0 1+X 1 1)) ≤ ((1 : ℝ)*(X 0 0+X 1 0)) ∧ ((1 : ℝ)*(X 0 0+X 1 0)) ≤ ((1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.ordered 2
    change 0 ≤ ((1 : ℝ)*pair X 2 1) ∧ ((1 : ℝ)*pair X 2 1) ≤ ((1 : ℝ)*pair X 2 0) ∧ ((1 : ℝ)*pair X 2 0) ≤ ((1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have base7 : ((1 : ℝ)*T) ≤ (80697/50000 : ℝ) := by
    linarith only [f.Tcap]
  have base11 : ((1 : ℝ)*X 0 1+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    linarith only [(f.coord 0 1).2]
  have base19 : ((1 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    linarith only [(f.coord 1 2).2]
  have base21 : ((1 : ℝ)*X 2 0+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    linarith only [(f.coord 2 0).2]
  have base33 : ((-1 : ℝ)*N 1+(-1 : ℝ)*N 2+(1 : ℝ)*P 0) ≤ (0 : ℝ) := by
    linarith only [f.Ptriangle 0,f.sum]
  have base40 : ((-1 : ℝ)*X 1 1+(1 : ℝ)*X 1 2+(-1 : ℝ)*X 2 1+(1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order0.2.1]
  have base43 : ((-1 : ℝ)*N 0+(-1 : ℝ)*N 2+(1 : ℝ)*P 1) ≤ (0 : ℝ) := by
    linarith only [f.Ptriangle 1,f.sum]
  have base50 : ((1 : ℝ)*X 0 0+(-1 : ℝ)*X 0 2+(1 : ℝ)*X 2 0+(-1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order1.2.1]
  have base53 : ((-1 : ℝ)*N 0+(-1 : ℝ)*N 1+(1 : ℝ)*P 2) ≤ (0 : ℝ) := by
    linarith only [f.Ptriangle 2,f.sum]
  have base60 : ((-1 : ℝ)*X 0 0+(1 : ℝ)*X 0 1+(-1 : ℝ)*X 1 0+(1 : ℝ)*X 1 1) ≤ (0 : ℝ) := by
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
  have s0_pow0 : (1 : ℝ) ^ (91/16 : ℝ) ≤ (1 : ℝ) := by
    have hpowers : (1 : ℝ)^91 ≤ (1 : ℝ)^16 := by
      have hnat : (1 : ℕ)^91*1^16 ≤ 1^16*1^91 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        1 1 1 1 91 16 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (1 : ℝ)) (X := (1 : ℝ)) (by norm_num) (by norm_num) 91 16 (by norm_num) hpowers
    exact h
  have s0_corner0a : (2 : ℝ) ≤ (11296095383713331/10000000000000000 : ℝ) ^ (91/16 : ℝ) := by
    have hpowers : (2 : ℝ)^16 ≤ (11296095383713331/10000000000000000 : ℝ)^91 := by
      have hnat : (2 : ℕ)^16*10000000000000000^91 ≤ 11296095383713331^91*1^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2 1 11296095383713331 10000000000000000 16 91 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (11296095383713331/10000000000000000 : ℝ)) (X := (2 : ℝ)) (by norm_num) 91 16 (by norm_num) hpowers
    exact h
  have s0_corner0b : (3 : ℝ) ≤ (12130800245449181/10000000000000000 : ℝ) ^ (91/16 : ℝ) := by
    have hpowers : (3 : ℝ)^16 ≤ (12130800245449181/10000000000000000 : ℝ)^91 := by
      have hnat : (3 : ℕ)^16*10000000000000000^91 ≤ 12130800245449181^91*1^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        3 1 12130800245449181 10000000000000000 16 91 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (12130800245449181/10000000000000000 : ℝ)) (X := (3 : ℝ)) (by norm_num) 91 16 (by norm_num) hpowers
    exact h
  have major_s0_0 : P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0))+(1296095383713331/10000000000000000 : ℝ)*((1 : ℝ)*(X 1 1+X 2 1))+(16694097234717/200000000000000 : ℝ)*((1 : ℝ)*(X 1 2+X 2 2)) := by
    have hh := chart_majorant (a := (91/16 : ℝ)) (rho := (1 : ℝ)) (alpha := (1296095383713331/10000000000000000 : ℝ)) (beta := (16694097234717/200000000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s0_pow0,s0_corner0a]) (by linarith only [s0_pow0,s0_corner0b])
      X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, true, true]] hX 0 (by
        change ((1 : ℝ)*pair X 0 1) ≤ (1 : ℝ)*((1 : ℝ)*pair X 0 0)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [order0.2.2])
    change lpNorm p (pair X 0) ≤ ((1 : ℝ)*pair X 0 0)+(1296095383713331/10000000000000000 : ℝ)*((1 : ℝ)*pair X 0 1)+(16694097234717/200000000000000 : ℝ)*((1 : ℝ)*pair X 0 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s0_pow1 : (1 : ℝ) ^ (91/16 : ℝ) ≤ (1 : ℝ) := by
    have hpowers : (1 : ℝ)^91 ≤ (1 : ℝ)^16 := by
      have hnat : (1 : ℕ)^91*1^16 ≤ 1^16*1^91 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        1 1 1 1 91 16 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (1 : ℝ)) (X := (1 : ℝ)) (by norm_num) (by norm_num) 91 16 (by norm_num) hpowers
    exact h
  have s0_corner1a : (2 : ℝ) ≤ (11296095383713331/10000000000000000 : ℝ) ^ (91/16 : ℝ) := by
    have hpowers : (2 : ℝ)^16 ≤ (11296095383713331/10000000000000000 : ℝ)^91 := by
      have hnat : (2 : ℕ)^16*10000000000000000^91 ≤ 11296095383713331^91*1^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2 1 11296095383713331 10000000000000000 16 91 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (11296095383713331/10000000000000000 : ℝ)) (X := (2 : ℝ)) (by norm_num) 91 16 (by norm_num) hpowers
    exact h
  have s0_corner1b : (3 : ℝ) ≤ (12130800245449181/10000000000000000 : ℝ) ^ (91/16 : ℝ) := by
    have hpowers : (3 : ℝ)^16 ≤ (12130800245449181/10000000000000000 : ℝ)^91 := by
      have hnat : (3 : ℕ)^16*10000000000000000^91 ≤ 12130800245449181^91*1^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        3 1 12130800245449181 10000000000000000 16 91 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (12130800245449181/10000000000000000 : ℝ)) (X := (3 : ℝ)) (by norm_num) 91 16 (by norm_num) hpowers
    exact h
  have major_s0_1 : P 1 ≤ ((1 : ℝ)*(X 0 1+X 2 1))+(1296095383713331/10000000000000000 : ℝ)*((1 : ℝ)*(X 0 2+X 2 2))+(16694097234717/200000000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 2 0)) := by
    have hh := chart_majorant (a := (91/16 : ℝ)) (rho := (1 : ℝ)) (alpha := (1296095383713331/10000000000000000 : ℝ)) (beta := (16694097234717/200000000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s0_pow1,s0_corner1a]) (by linarith only [s0_pow1,s0_corner1b])
      X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, true, true]] hX 1 (by
        change ((1 : ℝ)*pair X 1 2) ≤ (1 : ℝ)*((1 : ℝ)*pair X 1 1)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [order1.2.2])
    change lpNorm p (pair X 1) ≤ ((1 : ℝ)*pair X 1 1)+(1296095383713331/10000000000000000 : ℝ)*((1 : ℝ)*pair X 1 2)+(16694097234717/200000000000000 : ℝ)*((1 : ℝ)*pair X 1 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s0_pow2 : (1 : ℝ) ^ (91/16 : ℝ) ≤ (1 : ℝ) := by
    have hpowers : (1 : ℝ)^91 ≤ (1 : ℝ)^16 := by
      have hnat : (1 : ℕ)^91*1^16 ≤ 1^16*1^91 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        1 1 1 1 91 16 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (1 : ℝ)) (X := (1 : ℝ)) (by norm_num) (by norm_num) 91 16 (by norm_num) hpowers
    exact h
  have s0_corner2a : (2 : ℝ) ≤ (11296095383713331/10000000000000000 : ℝ) ^ (91/16 : ℝ) := by
    have hpowers : (2 : ℝ)^16 ≤ (11296095383713331/10000000000000000 : ℝ)^91 := by
      have hnat : (2 : ℕ)^16*10000000000000000^91 ≤ 11296095383713331^91*1^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2 1 11296095383713331 10000000000000000 16 91 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (11296095383713331/10000000000000000 : ℝ)) (X := (2 : ℝ)) (by norm_num) 91 16 (by norm_num) hpowers
    exact h
  have s0_corner2b : (3 : ℝ) ≤ (12130800245449181/10000000000000000 : ℝ) ^ (91/16 : ℝ) := by
    have hpowers : (3 : ℝ)^16 ≤ (12130800245449181/10000000000000000 : ℝ)^91 := by
      have hnat : (3 : ℕ)^16*10000000000000000^91 ≤ 12130800245449181^91*1^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        3 1 12130800245449181 10000000000000000 16 91 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (12130800245449181/10000000000000000 : ℝ)) (X := (3 : ℝ)) (by norm_num) 91 16 (by norm_num) hpowers
    exact h
  have major_s0_2 : P 2 ≤ ((1 : ℝ)*(X 0 2+X 1 2))+(1296095383713331/10000000000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 1 0))+(16694097234717/200000000000000 : ℝ)*((1 : ℝ)*(X 0 1+X 1 1)) := by
    have hh := chart_majorant (a := (91/16 : ℝ)) (rho := (1 : ℝ)) (alpha := (1296095383713331/10000000000000000 : ℝ)) (beta := (16694097234717/200000000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s0_pow2,s0_corner2a]) (by linarith only [s0_pow2,s0_corner2b])
      X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, true, true]] hX 2 (by
        change ((1 : ℝ)*pair X 2 0) ≤ (1 : ℝ)*((1 : ℝ)*pair X 2 2)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [order2.2.2])
    change lpNorm p (pair X 2) ≤ ((1 : ℝ)*pair X 2 2)+(1296095383713331/10000000000000000 : ℝ)*((1 : ℝ)*pair X 2 0)+(16694097234717/200000000000000 : ℝ)*((1 : ℝ)*pair X 2 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have sp_s0_0 : ((-3705171/200000000 : ℝ)*X 0 0+(680731233/1250000000 : ℝ)*X 0 1+(2872176341/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c328087_s0_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_1 : ((2872176341/5000000000 : ℝ)*X 1 0+(-3705171/200000000 : ℝ)*X 1 1+(680731233/1250000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c328087_s0_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_2 : ((1089169973/2000000000 : ℝ)*X 2 0+(2872176341/5000000000 : ℝ)*X 2 1+(-3705171/200000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c328087_s0_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_7 : ((-155027543/1000000000 : ℝ)*X 0 0+(1004798507/10000000000 : ℝ)*X 0 1+(8591121547/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c328087_s0_7 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_8 : ((853907809/2000000000 : ℝ)*X 1 0+(-31593413/1250000000 : ℝ)*X 1 1+(1706387591/2500000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c328087_s0_8 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_9 : ((2183527299/10000000000 : ℝ)*X 2 0+(2165587857/2500000000 : ℝ)*X 2 1+(-3536471/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c328087_s0_9 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_13 : ((1009387761/5000000000 : ℝ)*X 0 0+(7033144223/10000000000 : ℝ)*X 0 1+(2654540597/10000000000 : ℝ)*X 0 2+(1009387761/5000000000 : ℝ)*X 1 0+(7033144223/10000000000 : ℝ)*X 1 1+(2654540597/10000000000 : ℝ)*X 1 2+(1009387761/5000000000 : ℝ)*X 2 0+(7033144223/10000000000 : ℝ)*X 2 1+(2654540597/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c328087_s0_13 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_14 : ((-3536471/10000000000 : ℝ)*X 0 0+(2183527299/10000000000 : ℝ)*X 0 1+(2165587857/2500000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c328087_s0_14 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_15 : ((8591121547/10000000000 : ℝ)*X 1 0+(-155027543/1000000000 : ℝ)*X 1 1+(1004798507/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c328087_s0_15 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_16 : ((1706387591/2500000000 : ℝ)*X 2 0+(853907809/2000000000 : ℝ)*X 2 1+(-31593413/1250000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c328087_s0_16 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_20 : ((2654540597/10000000000 : ℝ)*X 0 0+(1009387761/5000000000 : ℝ)*X 0 1+(7033144223/10000000000 : ℝ)*X 0 2+(2654540597/10000000000 : ℝ)*X 1 0+(1009387761/5000000000 : ℝ)*X 1 1+(7033144223/10000000000 : ℝ)*X 1 2+(2654540597/10000000000 : ℝ)*X 2 0+(1009387761/5000000000 : ℝ)*X 2 1+(7033144223/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c328087_s0_20 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_21 : ((-31593413/1250000000 : ℝ)*X 0 0+(1706387591/2500000000 : ℝ)*X 0 1+(853907809/2000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c328087_s0_21 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_22 : ((2165587857/2500000000 : ℝ)*X 1 0+(-3536471/10000000000 : ℝ)*X 1 1+(2183527299/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c328087_s0_22 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_23 : ((1004798507/10000000000 : ℝ)*X 2 0+(8591121547/10000000000 : ℝ)*X 2 1+(-155027543/1000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c328087_s0_23 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_27 : ((7033144223/10000000000 : ℝ)*X 0 0+(2654540597/10000000000 : ℝ)*X 0 1+(1009387761/5000000000 : ℝ)*X 0 2+(7033144223/10000000000 : ℝ)*X 1 0+(2654540597/10000000000 : ℝ)*X 1 1+(1009387761/5000000000 : ℝ)*X 1 2+(7033144223/10000000000 : ℝ)*X 2 0+(2654540597/10000000000 : ℝ)*X 2 1+(1009387761/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c328087_s0_27 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have ratio_s0_0 : (0 : ℝ) ≤ ((11899/20000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(11899/20000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (1126795242238107418857/100000000000000000000000000 : ℝ) := by norm_num
    linear_combination (238683685109/200000000000 : ℝ)*(base7) + (2933347/1000000000000 : ℝ)*(base19) + (193049066677/1000000000000 : ℝ)*(base50) + (2087443/1000000000000 : ℝ)*(base53) + (46411873171/1000000000000 : ℝ)*(base60) + (10865395229/8000000000 : ℝ)*(major_s0_0) + (10865395229/8000000000 : ℝ)*(major_s0_1) + (679086158091/500000000000 : ℝ)*(major_s0_2) + (2808373/500000000000 : ℝ)*(sp_s0_0) + (1448316599023/1000000000000 : ℝ)*(sp_s0_7) + (724172924433/500000000000 : ℝ)*(sp_s0_8) + (289670173931/200000000000 : ℝ)*(sp_s0_9) + (1819377362577/1000000000000 : ℝ)*(sp_s0_13) + (26566443/1000000000000 : ℝ)*(sp_s0_14) + (78244867129/125000000000 : ℝ)*(f.failure) + (289670173931/200000000000 : ℝ)*(f.sum) + (365913534530377/2500000000000000000000000000 : ℝ)*base62 + (38445917684753/100000000000000000000000000 : ℝ)*base64 + (22977907689799/80000000000000000000000000 : ℝ)*base67 + (1155195508211121/5000000000000000000000000000 : ℝ)*base69 + (272266278210017/400000000000000000000000000 : ℝ)*base70 + (1227867145687/1600000000000000000000000 : ℝ)*base72 + (395759361047/1600000000000000000000000 : ℝ)*base74 + (3729528990201/80000000000000000000000000 : ℝ)*base76 + (14957391645449/80000000000000000000000000 : ℝ)*base79 + (1/1000000000000 : ℝ)*base83 + (91/500000000000000 : ℝ)*base87 + (91/500000000000000 : ℝ)*base89 + (91/500000000000000 : ℝ)*base91 + hcertificate_margin
  have ratio_s0_1 : (0 : ℝ) ≤ ((11899/20000 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(11899/20000 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) := by
    have hcertificate_margin : (0 : ℝ) ≤ (1126795242238107418857/100000000000000000000000000 : ℝ) := by norm_num
    linear_combination (238683685109/200000000000 : ℝ)*(base7) + (2933347/1000000000000 : ℝ)*(base21) + (2087443/1000000000000 : ℝ)*(base33) + (46411873171/1000000000000 : ℝ)*(base40) + (193049066677/1000000000000 : ℝ)*(base60) + (679086158091/500000000000 : ℝ)*(major_s0_0) + (10865395229/8000000000 : ℝ)*(major_s0_1) + (10865395229/8000000000 : ℝ)*(major_s0_2) + (2808373/500000000000 : ℝ)*(sp_s0_1) + (289670173931/200000000000 : ℝ)*(sp_s0_14) + (1448316599023/1000000000000 : ℝ)*(sp_s0_15) + (724172924433/500000000000 : ℝ)*(sp_s0_16) + (1819377362577/1000000000000 : ℝ)*(sp_s0_20) + (26566443/1000000000000 : ℝ)*(sp_s0_22) + (78244867129/125000000000 : ℝ)*(f.failure) + (289670173931/200000000000 : ℝ)*(f.sum) + (14957391645449/80000000000000000000000000 : ℝ)*base63 + (395759361047/1600000000000000000000000 : ℝ)*base64 + (3729528990201/80000000000000000000000000 : ℝ)*base66 + (22977907689799/80000000000000000000000000 : ℝ)*base69 + (365913534530377/2500000000000000000000000000 : ℝ)*base70 + (38445917684753/100000000000000000000000000 : ℝ)*base72 + (1227867145687/1600000000000000000000000 : ℝ)*base74 + (1155195508211121/5000000000000000000000000000 : ℝ)*base77 + (272266278210017/400000000000000000000000000 : ℝ)*base78 + (1/1000000000000 : ℝ)*base85 + (91/500000000000000 : ℝ)*base87 + (91/500000000000000 : ℝ)*base89 + (91/500000000000000 : ℝ)*base91 + hcertificate_margin
  have ratio_s0_2 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(11899/20000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(11899/20000 : ℝ)*X 1 2) := by
    have hcertificate_margin : (0 : ℝ) ≤ (1126795242069605038857/100000000000000000000000000 : ℝ) := by norm_num
    linear_combination (238683685109/200000000000 : ℝ)*(base7) + (2933347/1000000000000 : ℝ)*(base11) + (193049066677/1000000000000 : ℝ)*(base40) + (2087443/1000000000000 : ℝ)*(base43) + (46411873171/1000000000000 : ℝ)*(base50) + (10865395229/8000000000 : ℝ)*(major_s0_0) + (679086158091/500000000000 : ℝ)*(major_s0_1) + (10865395229/8000000000 : ℝ)*(major_s0_2) + (2808373/500000000000 : ℝ)*(sp_s0_2) + (26566443/1000000000000 : ℝ)*(sp_s0_9) + (724172924433/500000000000 : ℝ)*(sp_s0_21) + (289670173931/200000000000 : ℝ)*(sp_s0_22) + (1448316599023/1000000000000 : ℝ)*(sp_s0_23) + (1819377362577/1000000000000 : ℝ)*(sp_s0_27) + (78244867129/125000000000 : ℝ)*(f.failure) + (289670173931/200000000000 : ℝ)*(f.sum) + (272266278210017/400000000000000000000000000 : ℝ)*base62 + (1227867145687/1600000000000000000000000 : ℝ)*base64 + (1155195508211121/5000000000000000000000000000 : ℝ)*base67 + (3729528990201/80000000000000000000000000 : ℝ)*base68 + (14957391645449/80000000000000000000000000 : ℝ)*base71 + (395759361047/1600000000000000000000000 : ℝ)*base72 + (38502085144753/100000000000000000000000000 : ℝ)*base74 + (22977907689799/80000000000000000000000000 : ℝ)*base77 + (365913534530377/2500000000000000000000000000 : ℝ)*base78 + (1/1000000000000 : ℝ)*base81 + (91/500000000000000 : ℝ)*base87 + (91/500000000000000 : ℝ)*base89 + (91/500000000000000 : ℝ)*base91 + hcertificate_margin
  have s1_pow0 : (11899/20000 : ℝ) ^ (91/16 : ℝ) ≤ (2608120609577806253/50000000000000000000 : ℝ) := by
    have hpowers : (11899/20000 : ℝ)^91 ≤ (2608120609577806253/50000000000000000000 : ℝ)^16 := by
      have hnat : (11899 : ℕ)^91*50000000000000000000^16 ≤ 2608120609577806253^16*20000^91 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        11899 20000 2608120609577806253 50000000000000000000 91 16 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (11899/20000 : ℝ)) (X := (2608120609577806253/50000000000000000000 : ℝ)) (by norm_num) (by norm_num) 91 16 (by norm_num) hpowers
    exact h
  have s1_corner0a : (52608120609577806253/50000000000000000000 : ℝ) ≤ (10089803005316149/10000000000000000 : ℝ) ^ (91/16 : ℝ) := by
    have hpowers : (52608120609577806253/50000000000000000000 : ℝ)^16 ≤ (10089803005316149/10000000000000000 : ℝ)^91 := by
      have hnat : (52608120609577806253 : ℕ)^16*10000000000000000^91 ≤ 10089803005316149^91*50000000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        52608120609577806253 50000000000000000000 10089803005316149 10000000000000000 16 91 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10089803005316149/10000000000000000 : ℝ)) (X := (52608120609577806253/50000000000000000000 : ℝ)) (by norm_num) 91 16 (by norm_num) hpowers
    exact h
  have s1_corner0b : (27608120609577806253/25000000000000000000 : ℝ) ≤ (10176008603206021/10000000000000000 : ℝ) ^ (91/16 : ℝ) := by
    have hpowers : (27608120609577806253/25000000000000000000 : ℝ)^16 ≤ (10176008603206021/10000000000000000 : ℝ)^91 := by
      have hnat : (27608120609577806253 : ℕ)^16*10000000000000000^91 ≤ 10176008603206021^91*25000000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        27608120609577806253 25000000000000000000 10176008603206021 10000000000000000 16 91 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10176008603206021/10000000000000000 : ℝ)) (X := (27608120609577806253/25000000000000000000 : ℝ)) (by norm_num) 91 16 (by norm_num) hpowers
    exact h
  have major_s1_0 : P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0))+(89803005316149/5949500000000000 : ℝ)*((1 : ℝ)*(X 1 1+X 2 1))+(5387849868117/371843750000000 : ℝ)*((1 : ℝ)*(X 1 2+X 2 2)) := by
    have hh := chart_majorant (a := (91/16 : ℝ)) (rho := (11899/20000 : ℝ)) (alpha := (89803005316149/5949500000000000 : ℝ)) (beta := (5387849868117/371843750000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s1_pow0,s1_corner0a]) (by linarith only [s1_pow0,s1_corner0b])
      X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, true, true]] hX 0 (by
        change ((1 : ℝ)*pair X 0 1) ≤ (11899/20000 : ℝ)*((1 : ℝ)*pair X 0 0)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s0_0])
    change lpNorm p (pair X 0) ≤ ((1 : ℝ)*pair X 0 0)+(89803005316149/5949500000000000 : ℝ)*((1 : ℝ)*pair X 0 1)+(5387849868117/371843750000000 : ℝ)*((1 : ℝ)*pair X 0 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s1_pow1 : (11899/20000 : ℝ) ^ (91/16 : ℝ) ≤ (2608120609577806253/50000000000000000000 : ℝ) := by
    have hpowers : (11899/20000 : ℝ)^91 ≤ (2608120609577806253/50000000000000000000 : ℝ)^16 := by
      have hnat : (11899 : ℕ)^91*50000000000000000000^16 ≤ 2608120609577806253^16*20000^91 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        11899 20000 2608120609577806253 50000000000000000000 91 16 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (11899/20000 : ℝ)) (X := (2608120609577806253/50000000000000000000 : ℝ)) (by norm_num) (by norm_num) 91 16 (by norm_num) hpowers
    exact h
  have s1_corner1a : (52608120609577806253/50000000000000000000 : ℝ) ≤ (10089803005316149/10000000000000000 : ℝ) ^ (91/16 : ℝ) := by
    have hpowers : (52608120609577806253/50000000000000000000 : ℝ)^16 ≤ (10089803005316149/10000000000000000 : ℝ)^91 := by
      have hnat : (52608120609577806253 : ℕ)^16*10000000000000000^91 ≤ 10089803005316149^91*50000000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        52608120609577806253 50000000000000000000 10089803005316149 10000000000000000 16 91 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10089803005316149/10000000000000000 : ℝ)) (X := (52608120609577806253/50000000000000000000 : ℝ)) (by norm_num) 91 16 (by norm_num) hpowers
    exact h
  have s1_corner1b : (27608120609577806253/25000000000000000000 : ℝ) ≤ (10176008603206021/10000000000000000 : ℝ) ^ (91/16 : ℝ) := by
    have hpowers : (27608120609577806253/25000000000000000000 : ℝ)^16 ≤ (10176008603206021/10000000000000000 : ℝ)^91 := by
      have hnat : (27608120609577806253 : ℕ)^16*10000000000000000^91 ≤ 10176008603206021^91*25000000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        27608120609577806253 25000000000000000000 10176008603206021 10000000000000000 16 91 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10176008603206021/10000000000000000 : ℝ)) (X := (27608120609577806253/25000000000000000000 : ℝ)) (by norm_num) 91 16 (by norm_num) hpowers
    exact h
  have major_s1_1 : P 1 ≤ ((1 : ℝ)*(X 0 1+X 2 1))+(89803005316149/5949500000000000 : ℝ)*((1 : ℝ)*(X 0 2+X 2 2))+(5387849868117/371843750000000 : ℝ)*((1 : ℝ)*(X 0 0+X 2 0)) := by
    have hh := chart_majorant (a := (91/16 : ℝ)) (rho := (11899/20000 : ℝ)) (alpha := (89803005316149/5949500000000000 : ℝ)) (beta := (5387849868117/371843750000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s1_pow1,s1_corner1a]) (by linarith only [s1_pow1,s1_corner1b])
      X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, true, true]] hX 1 (by
        change ((1 : ℝ)*pair X 1 2) ≤ (11899/20000 : ℝ)*((1 : ℝ)*pair X 1 1)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s0_1])
    change lpNorm p (pair X 1) ≤ ((1 : ℝ)*pair X 1 1)+(89803005316149/5949500000000000 : ℝ)*((1 : ℝ)*pair X 1 2)+(5387849868117/371843750000000 : ℝ)*((1 : ℝ)*pair X 1 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s1_pow2 : (11899/20000 : ℝ) ^ (91/16 : ℝ) ≤ (2608120609577806253/50000000000000000000 : ℝ) := by
    have hpowers : (11899/20000 : ℝ)^91 ≤ (2608120609577806253/50000000000000000000 : ℝ)^16 := by
      have hnat : (11899 : ℕ)^91*50000000000000000000^16 ≤ 2608120609577806253^16*20000^91 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        11899 20000 2608120609577806253 50000000000000000000 91 16 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (11899/20000 : ℝ)) (X := (2608120609577806253/50000000000000000000 : ℝ)) (by norm_num) (by norm_num) 91 16 (by norm_num) hpowers
    exact h
  have s1_corner2a : (52608120609577806253/50000000000000000000 : ℝ) ≤ (10089803005316149/10000000000000000 : ℝ) ^ (91/16 : ℝ) := by
    have hpowers : (52608120609577806253/50000000000000000000 : ℝ)^16 ≤ (10089803005316149/10000000000000000 : ℝ)^91 := by
      have hnat : (52608120609577806253 : ℕ)^16*10000000000000000^91 ≤ 10089803005316149^91*50000000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        52608120609577806253 50000000000000000000 10089803005316149 10000000000000000 16 91 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10089803005316149/10000000000000000 : ℝ)) (X := (52608120609577806253/50000000000000000000 : ℝ)) (by norm_num) 91 16 (by norm_num) hpowers
    exact h
  have s1_corner2b : (27608120609577806253/25000000000000000000 : ℝ) ≤ (10176008603206021/10000000000000000 : ℝ) ^ (91/16 : ℝ) := by
    have hpowers : (27608120609577806253/25000000000000000000 : ℝ)^16 ≤ (10176008603206021/10000000000000000 : ℝ)^91 := by
      have hnat : (27608120609577806253 : ℕ)^16*10000000000000000^91 ≤ 10176008603206021^91*25000000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        27608120609577806253 25000000000000000000 10176008603206021 10000000000000000 16 91 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10176008603206021/10000000000000000 : ℝ)) (X := (27608120609577806253/25000000000000000000 : ℝ)) (by norm_num) 91 16 (by norm_num) hpowers
    exact h
  have major_s1_2 : P 2 ≤ ((1 : ℝ)*(X 0 2+X 1 2))+(89803005316149/5949500000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 1 0))+(5387849868117/371843750000000 : ℝ)*((1 : ℝ)*(X 0 1+X 1 1)) := by
    have hh := chart_majorant (a := (91/16 : ℝ)) (rho := (11899/20000 : ℝ)) (alpha := (89803005316149/5949500000000000 : ℝ)) (beta := (5387849868117/371843750000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s1_pow2,s1_corner2a]) (by linarith only [s1_pow2,s1_corner2b])
      X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, true, true]] hX 2 (by
        change ((1 : ℝ)*pair X 2 0) ≤ (11899/20000 : ℝ)*((1 : ℝ)*pair X 2 2)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s0_2])
    change lpNorm p (pair X 2) ≤ ((1 : ℝ)*pair X 2 2)+(89803005316149/5949500000000000 : ℝ)*((1 : ℝ)*pair X 2 0)+(5387849868117/371843750000000 : ℝ)*((1 : ℝ)*pair X 2 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have sp_s1_0 : ((-251210537/2500000000 : ℝ)*X 0 0+(5338976611/10000000000 : ℝ)*X 0 1+(2671434239/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c328087_s1_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_1 : ((1335717601/2500000000 : ℝ)*X 1 0+(-12560517/125000000 : ℝ)*X 1 1+(2669487621/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c328087_s1_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_2 : ((5338974049/10000000000 : ℝ)*X 2 0+(2671435453/5000000000 : ℝ)*X 2 1+(-502421169/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c328087_s1_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_7 : ((-58284703/625000000 : ℝ)*X 0 0+(4497963389/10000000000 : ℝ)*X 0 1+(3103076783/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c328087_s1_7 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_8 : ((5629670843/10000000000 : ℝ)*X 1 0+(-233446651/10000000000 : ℝ)*X 1 1+(2768468189/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c328087_s1_8 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_9 : ((870581069/2000000000 : ℝ)*X 2 0+(3388594891/5000000000 : ℝ)*X 2 1+(-39386901/2000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c328087_s1_9 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_13 : ((3563337679/10000000000 : ℝ)*X 0 0+(1240507779/2500000000 : ℝ)*X 0 1+(1760644279/5000000000 : ℝ)*X 0 2+(3563337679/10000000000 : ℝ)*X 1 0+(1240507779/2500000000 : ℝ)*X 1 1+(1760644279/5000000000 : ℝ)*X 1 2+(3563337679/10000000000 : ℝ)*X 2 0+(1240507779/2500000000 : ℝ)*X 2 1+(1760644279/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c328087_s1_13 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_14 : ((-39386901/2000000000 : ℝ)*X 0 0+(870581069/2000000000 : ℝ)*X 0 1+(3388594891/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c328087_s1_14 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_15 : ((3103076783/5000000000 : ℝ)*X 1 0+(-58284703/625000000 : ℝ)*X 1 1+(4497963389/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c328087_s1_15 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_16 : ((2768468189/5000000000 : ℝ)*X 2 0+(5629670843/10000000000 : ℝ)*X 2 1+(-233446651/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c328087_s1_16 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_20 : ((1760644279/5000000000 : ℝ)*X 0 0+(3563337679/10000000000 : ℝ)*X 0 1+(1240507779/2500000000 : ℝ)*X 0 2+(1760644279/5000000000 : ℝ)*X 1 0+(3563337679/10000000000 : ℝ)*X 1 1+(1240507779/2500000000 : ℝ)*X 1 2+(1760644279/5000000000 : ℝ)*X 2 0+(3563337679/10000000000 : ℝ)*X 2 1+(1240507779/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c328087_s1_20 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_21 : ((-233446651/10000000000 : ℝ)*X 0 0+(2768468189/5000000000 : ℝ)*X 0 1+(5629670843/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c328087_s1_21 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_22 : ((3388594891/5000000000 : ℝ)*X 1 0+(-39386901/2000000000 : ℝ)*X 1 1+(870581069/2000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c328087_s1_22 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_23 : ((4497963389/10000000000 : ℝ)*X 2 0+(3103076783/5000000000 : ℝ)*X 2 1+(-58284703/625000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c328087_s1_23 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_27 : ((1240507779/2500000000 : ℝ)*X 0 0+(1760644279/5000000000 : ℝ)*X 0 1+(3563337679/10000000000 : ℝ)*X 0 2+(1240507779/2500000000 : ℝ)*X 1 0+(1760644279/5000000000 : ℝ)*X 1 1+(3563337679/10000000000 : ℝ)*X 1 2+(1240507779/2500000000 : ℝ)*X 2 0+(1760644279/5000000000 : ℝ)*X 2 1+(3563337679/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c328087_s1_27 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have ratio_s1_0 : (0 : ℝ) ≤ ((607/2000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(607/2000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (103476261937600731/10000000000000000000000 : ℝ) := by norm_num
    linear_combination (6372493/1000000000000 : ℝ)*(base19) + (398911986289/1000000000000 : ℝ)*(base50) + (45536539207/125000000000 : ℝ)*(base60) + (1947914761011/500000000000 : ℝ)*(major_s1_0) + (1947914761011/500000000000 : ℝ)*(major_s1_1) + (1947914761011/500000000000 : ℝ)*(major_s1_2) + (52987/8000000000 : ℝ)*(sp_s1_0) + (1294989/25000000000 : ℝ)*(sp_s1_1) + (2998049893451/500000000000 : ℝ)*(sp_s1_7) + (5996077421847/1000000000000 : ℝ)*(sp_s1_8) + (2998037095001/500000000000 : ℝ)*(sp_s1_9) + (448880000233/250000000000 : ℝ)*(sp_s1_13) + (3647953/125000000000 : ℝ)*(sp_s1_21) + (30701949/500000000000 : ℝ)*(sp_s1_23) + (448880000233/250000000000 : ℝ)*(f.failure) + (59961355939/10000000000 : ℝ)*(f.sum) + (344497852572569/2974750000000000000000000000 : ℝ)*base62 + (1012460374077233/2974750000000000000000000000 : ℝ)*base64 + (48554043036611/2974750000000000000000000000 : ℝ)*base66 + (469594793385341/743687500000000000000000000 : ℝ)*base69 + (380289808806197/1487375000000000000000000000 : ℝ)*base70 + (224875198064571/1487375000000000000000000000 : ℝ)*base73 + (9251565261037/185921875000000000000000000 : ℝ)*base75 + (952960074525239/2974750000000000000000000000 : ℝ)*base77 + (537974248510781/2974750000000000000000000000 : ℝ)*base79 + (1/1000000000000 : ℝ)*base81 + (207/1000000000000000 : ℝ)*base87 + (207/1000000000000000 : ℝ)*base89 + (207/1000000000000000 : ℝ)*base91 + hcertificate_margin
  have ratio_s1_1 : (0 : ℝ) ≤ ((607/2000 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(607/2000 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) := by
    have hcertificate_margin : (0 : ℝ) ≤ (7695388255092598853637/743687500000000000000000000 : ℝ) := by norm_num
    linear_combination (6372503/1000000000000 : ℝ)*(base21) + (72858462731/200000000000 : ℝ)*(base40) + (24931999143/62500000000 : ℝ)*(base60) + (3895829522021/1000000000000 : ℝ)*(major_s1_0) + (3895829522021/1000000000000 : ℝ)*(major_s1_1) + (3895829522021/1000000000000 : ℝ)*(major_s1_2) + (3311701/500000000000 : ℝ)*(sp_s1_1) + (809367/15625000000 : ℝ)*(sp_s1_2) + (30701951/500000000000 : ℝ)*(sp_s1_7) + (5836723/200000000000 : ℝ)*(sp_s1_8) + (2998037094999/500000000000 : ℝ)*(sp_s1_14) + (5996099786883/1000000000000 : ℝ)*(sp_s1_15) + (599607742191/100000000000 : ℝ)*(sp_s1_16) + (448880000233/250000000000 : ℝ)*(sp_s1_20) + (448880000233/250000000000 : ℝ)*(f.failure) + (59961355939/10000000000 : ℝ)*(f.sum) + (3298929861993059/5949500000000000000000000000 : ℝ)*base62 + (8460290165493/371843750000000000000000000 : ℝ)*base64 + (2774430869428871/5949500000000000000000000000 : ℝ)*base66 + (5202438244213521/5949500000000000000000000000 : ℝ)*base68 + (379588046421391/5949500000000000000000000000 : ℝ)*base71 + (993450204423019/2974750000000000000000000000 : ℝ)*base72 + (837168100492661/743687500000000000000000000 : ℝ)*base74 + (5843877874598571/5949500000000000000000000000 : ℝ)*base76 + (98665150966341/5949500000000000000000000000 : ℝ)*base79 + (1/1000000000000 : ℝ)*base85 + (1207/1000000000000000 : ℝ)*base87 + (1207/1000000000000000 : ℝ)*base89 + (1207/1000000000000000 : ℝ)*base91 + hcertificate_margin
  have ratio_s1_2 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(607/2000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(607/2000 : ℝ)*X 1 2) := by
    have hcertificate_margin : (0 : ℝ) ≤ (4139051767718499/400000000000000000000 : ℝ) := by norm_num
    linear_combination (254899/40000000000 : ℝ)*(base11) + (398911986289/1000000000000 : ℝ)*(base40) + (364292313657/1000000000000 : ℝ)*(base50) + (1947914761011/500000000000 : ℝ)*(major_s1_0) + (1947914761011/500000000000 : ℝ)*(major_s1_1) + (1947914761011/500000000000 : ℝ)*(major_s1_2) + (51799513/1000000000000 : ℝ)*(sp_s1_0) + (331169/50000000000 : ℝ)*(sp_s1_2) + (61403893/1000000000000 : ℝ)*(sp_s1_15) + (29183631/1000000000000 : ℝ)*(sp_s1_16) + (749509677739/125000000000 : ℝ)*(sp_s1_21) + (5996074190007/1000000000000 : ℝ)*(sp_s1_22) + (5996099786889/1000000000000 : ℝ)*(sp_s1_23) + (448880000233/250000000000 : ℝ)*(sp_s1_27) + (448880000233/250000000000 : ℝ)*(f.failure) + (59961355939/10000000000 : ℝ)*(f.sum) + (1128108600125869/2974750000000000000000000000 : ℝ)*base62 + (484685415998967/2974750000000000000000000000 : ℝ)*base65 + (376774823108089/2974750000000000000000000000 : ℝ)*base67 + (103615082752239/2974750000000000000000000000 : ℝ)*base69 + (139042413527211/743687500000000000000000000 : ℝ)*base70 + (90945188092773/743687500000000000000000000 : ℝ)*base73 + (1015677293715133/2974750000000000000000000000 : ℝ)*base74 + (250894751644893/1487375000000000000000000000 : ℝ)*base76 + (689470893556553/1487375000000000000000000000 : ℝ)*base79 + (207/1000000000000000 : ℝ)*base87 + (207/1000000000000000 : ℝ)*base89 + (207/1000000000000000 : ℝ)*base91 + hcertificate_margin
  exact ⟨ratio_s1_0,ratio_s1_1,ratio_s1_2⟩

end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4
theorem coarse_distinct_p028_positive87 (p : ℝ) (hpa : (91/16 : ℝ) ≤ p) (hpb : p ≤ (93/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ)
    (hX : OrderedChart p (8679/4000 : ℝ) (80697/50000 : ℝ) (82433/100000 : ℝ) X (distinctOrders 87) (fun _ _ => true)) :
    ∀ j h, j ≠ h → |pair X j h| ≤ (2/5:ℝ)*pair X j j := by
  have ho : distinctOrders 87=![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] := by decide
  have hs : ![![true, true, true], ![true, true, true], ![true, true, true]]=(fun (_ _ : Fin 3) => true) := by decide
  have hh := collision_c328087 p hpa (by linarith only [hpb]) X (by simpa only [ho,hs] using hX)
  apply positive_chart_tailratio hX (by decide)
  intro j
  have hn := positive_chart_nonnegative hX j j
  fin_cases j
  · change 0 ≤ pair X 0 0 at hn
    change pair X 0 1 ≤ (2/5:ℝ)*pair X 0 0
    simp only [pair0,pair1,pair2,Pi.add_apply] at hn ⊢
    linarith only [hh.1,hn]
  · change 0 ≤ pair X 1 1 at hn
    change pair X 1 2 ≤ (2/5:ℝ)*pair X 1 1
    simp only [pair0,pair1,pair2,Pi.add_apply] at hn ⊢
    linarith only [hh.2.1,hn]
  · change 0 ≤ pair X 2 2 at hn
    change pair X 2 0 ≤ (2/5:ℝ)*pair X 2 2
    simp only [pair0,pair1,pair2,Pi.add_apply] at hn ⊢
    linarith only [hh.2.2,hn]

end HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem solution (p : ℝ) (hpa : (91/16 : ℝ) ≤ p) (hpb : p ≤ (93/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ)
    (hX : OrderedChart p (8679/4000 : ℝ) (80697/50000 : ℝ) (82433/100000 : ℝ) X (distinctOrders 87) (fun _ _ => true)) :
    ∀ j h, j ≠ h → |pair X j h| ≤ (2/5:ℝ)*pair X j j := by
  exact HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p028_positive87 p hpa hpb X hX

#print axioms solution
