-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p002_b033
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T15:13:52.038129+00:00
-- url     : https://prove2.me/submissions/1f8e4d95-06c8-4178-beb0-d5f401235d72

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
theorem collision_support_c302078_s0_0 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (131/32 : ℝ)) (x : Fin 3 → ℝ) :
    (-30407687/100000000 : ℝ)*x 0 + (30407687/100000000 : ℝ)*x 1 + (-1669512237/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (30407687/100000000 : ℝ)^131 ≤ (20695070252227/100000000000000 : ℝ)^99 := by
    have hnat : (30407687 : ℕ)^131*100000000000000^99 ≤ 20695070252227^99*100000000^131 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      30407687 100000000 20695070252227 100000000000000 131 99 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (30407687/100000000 : ℝ)^131 ≤ (20695070252227/100000000000000 : ℝ)^99 := by
    have hnat : (30407687 : ℕ)^131*100000000000000^99 ≤ 20695070252227^99*100000000^131 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      30407687 100000000 20695070252227 100000000000000 131 99 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1669512237/2500000000 : ℝ)^131 ≤ (14652464870143/25000000000000 : ℝ)^99 := by
    have hnat : (1669512237 : ℕ)^131*25000000000000^99 ≤ 14652464870143^99*2500000000^131 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1669512237 2500000000 14652464870143 25000000000000 131 99 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (131/32 : ℝ)) 131 99 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-30407687/100000000 : ℝ), (30407687/100000000 : ℝ), (-1669512237/2500000000 : ℝ)] ![(20695070252227/100000000000000 : ℝ), (20695070252227/100000000000000 : ℝ), (14652464870143/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-30407687/100000000 : ℝ)|^131 ≤ (20695070252227/100000000000000 : ℝ)^99
        have hw : |(-30407687/100000000 : ℝ)|=(30407687/100000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(30407687/100000000 : ℝ)|^131 ≤ (20695070252227/100000000000000 : ℝ)^99
        have hw : |(30407687/100000000 : ℝ)|=(30407687/100000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1669512237/2500000000 : ℝ)|^131 ≤ (14652464870143/25000000000000 : ℝ)^99
        have hw : |(-1669512237/2500000000 : ℝ)|=(1669512237/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c302078_s0_1 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (131/32 : ℝ)) (x : Fin 3 → ℝ) :
    (1669512237/2500000000 : ℝ)*x 0 + (-30407687/100000000 : ℝ)*x 1 + (-30407687/100000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1669512237/2500000000 : ℝ)^131 ≤ (14652464870143/25000000000000 : ℝ)^99 := by
    have hnat : (1669512237 : ℕ)^131*25000000000000^99 ≤ 14652464870143^99*2500000000^131 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1669512237 2500000000 14652464870143 25000000000000 131 99 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (30407687/100000000 : ℝ)^131 ≤ (20695070252227/100000000000000 : ℝ)^99 := by
    have hnat : (30407687 : ℕ)^131*100000000000000^99 ≤ 20695070252227^99*100000000^131 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      30407687 100000000 20695070252227 100000000000000 131 99 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (30407687/100000000 : ℝ)^131 ≤ (20695070252227/100000000000000 : ℝ)^99 := by
    have hnat : (30407687 : ℕ)^131*100000000000000^99 ≤ 20695070252227^99*100000000^131 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      30407687 100000000 20695070252227 100000000000000 131 99 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (131/32 : ℝ)) 131 99 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1669512237/2500000000 : ℝ), (-30407687/100000000 : ℝ), (-30407687/100000000 : ℝ)] ![(14652464870143/25000000000000 : ℝ), (20695070252227/100000000000000 : ℝ), (20695070252227/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1669512237/2500000000 : ℝ)|^131 ≤ (14652464870143/25000000000000 : ℝ)^99
        have hw : |(1669512237/2500000000 : ℝ)|=(1669512237/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-30407687/100000000 : ℝ)|^131 ≤ (20695070252227/100000000000000 : ℝ)^99
        have hw : |(-30407687/100000000 : ℝ)|=(30407687/100000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-30407687/100000000 : ℝ)|^131 ≤ (20695070252227/100000000000000 : ℝ)^99
        have hw : |(-30407687/100000000 : ℝ)|=(30407687/100000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c302078_s0_2 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (131/32 : ℝ)) (x : Fin 3 → ℝ) :
    (30407687/100000000 : ℝ)*x 0 + (1669512237/2500000000 : ℝ)*x 1 + (30407687/100000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (30407687/100000000 : ℝ)^131 ≤ (20695070252227/100000000000000 : ℝ)^99 := by
    have hnat : (30407687 : ℕ)^131*100000000000000^99 ≤ 20695070252227^99*100000000^131 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      30407687 100000000 20695070252227 100000000000000 131 99 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1669512237/2500000000 : ℝ)^131 ≤ (14652464870143/25000000000000 : ℝ)^99 := by
    have hnat : (1669512237 : ℕ)^131*25000000000000^99 ≤ 14652464870143^99*2500000000^131 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1669512237 2500000000 14652464870143 25000000000000 131 99 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (30407687/100000000 : ℝ)^131 ≤ (20695070252227/100000000000000 : ℝ)^99 := by
    have hnat : (30407687 : ℕ)^131*100000000000000^99 ≤ 20695070252227^99*100000000^131 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      30407687 100000000 20695070252227 100000000000000 131 99 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (131/32 : ℝ)) 131 99 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(30407687/100000000 : ℝ), (1669512237/2500000000 : ℝ), (30407687/100000000 : ℝ)] ![(20695070252227/100000000000000 : ℝ), (14652464870143/25000000000000 : ℝ), (20695070252227/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(30407687/100000000 : ℝ)|^131 ≤ (20695070252227/100000000000000 : ℝ)^99
        have hw : |(30407687/100000000 : ℝ)|=(30407687/100000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1669512237/2500000000 : ℝ)|^131 ≤ (14652464870143/25000000000000 : ℝ)^99
        have hw : |(1669512237/2500000000 : ℝ)|=(1669512237/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(30407687/100000000 : ℝ)|^131 ≤ (20695070252227/100000000000000 : ℝ)^99
        have hw : |(30407687/100000000 : ℝ)|=(30407687/100000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c302078_s0_7 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (131/32 : ℝ)) (x : Fin 3 → ℝ) :
    (-420468113/1250000000 : ℝ)*x 0 + (1084094523/5000000000 : ℝ)*x 1 + (-7062806391/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (420468113/1250000000 : ℝ)^131 ≤ (11826247759857/50000000000000 : ℝ)^99 := by
    have hnat : (420468113 : ℕ)^131*50000000000000^99 ≤ 11826247759857^99*1250000000^131 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      420468113 1250000000 11826247759857 50000000000000 131 99 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1084094523/5000000000 : ℝ)^131 ≤ (3307061662659/25000000000000 : ℝ)^99 := by
    have hnat : (1084094523 : ℕ)^131*25000000000000^99 ≤ 3307061662659^99*5000000000^131 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1084094523 5000000000 3307061662659 25000000000000 131 99 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (7062806391/10000000000 : ℝ)^131 ≤ (15779814452893/25000000000000 : ℝ)^99 := by
    have hnat : (7062806391 : ℕ)^131*25000000000000^99 ≤ 15779814452893^99*10000000000^131 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      7062806391 10000000000 15779814452893 25000000000000 131 99 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (131/32 : ℝ)) 131 99 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-420468113/1250000000 : ℝ), (1084094523/5000000000 : ℝ), (-7062806391/10000000000 : ℝ)] ![(11826247759857/50000000000000 : ℝ), (3307061662659/25000000000000 : ℝ), (15779814452893/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-420468113/1250000000 : ℝ)|^131 ≤ (11826247759857/50000000000000 : ℝ)^99
        have hw : |(-420468113/1250000000 : ℝ)|=(420468113/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1084094523/5000000000 : ℝ)|^131 ≤ (3307061662659/25000000000000 : ℝ)^99
        have hw : |(1084094523/5000000000 : ℝ)|=(1084094523/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-7062806391/10000000000 : ℝ)|^131 ≤ (15779814452893/25000000000000 : ℝ)^99
        have hw : |(-7062806391/10000000000 : ℝ)|=(7062806391/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c302078_s0_8 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (131/32 : ℝ)) (x : Fin 3 → ℝ) :
    (6743747777/10000000000 : ℝ)*x 0 + (-2246770593/10000000000 : ℝ)*x 1 + (-1846299409/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (6743747777/10000000000 : ℝ)^131 ≤ (29687026421581/50000000000000 : ℝ)^99 := by
    have hnat : (6743747777 : ℕ)^131*50000000000000^99 ≤ 29687026421581^99*10000000000^131 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6743747777 10000000000 29687026421581 50000000000000 131 99 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2246770593/10000000000 : ℝ)^131 ≤ (173329133567/1250000000000 : ℝ)^99 := by
    have hnat : (2246770593 : ℕ)^131*1250000000000^99 ≤ 173329133567^99*10000000000^131 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2246770593 10000000000 173329133567 1250000000000 131 99 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1846299409/5000000000 : ℝ)^131 ≤ (26759616451159/100000000000000 : ℝ)^99 := by
    have hnat : (1846299409 : ℕ)^131*100000000000000^99 ≤ 26759616451159^99*5000000000^131 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1846299409 5000000000 26759616451159 100000000000000 131 99 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (131/32 : ℝ)) 131 99 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(6743747777/10000000000 : ℝ), (-2246770593/10000000000 : ℝ), (-1846299409/5000000000 : ℝ)] ![(29687026421581/50000000000000 : ℝ), (173329133567/1250000000000 : ℝ), (26759616451159/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(6743747777/10000000000 : ℝ)|^131 ≤ (29687026421581/50000000000000 : ℝ)^99
        have hw : |(6743747777/10000000000 : ℝ)|=(6743747777/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2246770593/10000000000 : ℝ)|^131 ≤ (173329133567/1250000000000 : ℝ)^99
        have hw : |(-2246770593/10000000000 : ℝ)|=(2246770593/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1846299409/5000000000 : ℝ)|^131 ≤ (26759616451159/100000000000000 : ℝ)^99
        have hw : |(-1846299409/5000000000 : ℝ)|=(1846299409/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c302078_s0_9 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (131/32 : ℝ)) (x : Fin 3 → ℝ) :
    (2292991009/10000000000 : ℝ)*x 0 + (76685747/100000000 : ℝ)*x 1 + (2429124869/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2292991009/10000000000 : ℝ)^131 ≤ (44515754613/312500000000 : ℝ)^99 := by
    have hnat : (2292991009 : ℕ)^131*312500000000^99 ≤ 44515754613^99*10000000000^131 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2292991009 10000000000 44515754613 312500000000 131 99 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (76685747/100000000 : ℝ)^131 ≤ (17595058307203/25000000000000 : ℝ)^99 := by
    have hnat : (76685747 : ℕ)^131*25000000000000^99 ≤ 17595058307203^99*100000000^131 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      76685747 100000000 17595058307203 25000000000000 131 99 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2429124869/10000000000 : ℝ)^131 ≤ (15374725278679/100000000000000 : ℝ)^99 := by
    have hnat : (2429124869 : ℕ)^131*100000000000000^99 ≤ 15374725278679^99*10000000000^131 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2429124869 10000000000 15374725278679 100000000000000 131 99 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (131/32 : ℝ)) 131 99 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2292991009/10000000000 : ℝ), (76685747/100000000 : ℝ), (2429124869/10000000000 : ℝ)] ![(44515754613/312500000000 : ℝ), (17595058307203/25000000000000 : ℝ), (15374725278679/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2292991009/10000000000 : ℝ)|^131 ≤ (44515754613/312500000000 : ℝ)^99
        have hw : |(2292991009/10000000000 : ℝ)|=(2292991009/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(76685747/100000000 : ℝ)|^131 ≤ (17595058307203/25000000000000 : ℝ)^99
        have hw : |(76685747/100000000 : ℝ)|=(76685747/100000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2429124869/10000000000 : ℝ)|^131 ≤ (15374725278679/100000000000000 : ℝ)^99
        have hw : |(2429124869/10000000000 : ℝ)|=(2429124869/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c302078_s0_13 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (131/32 : ℝ)) (x : Fin 3 → ℝ) :
    (3394367141/10000000000 : ℝ)*x 0 + (183359939/312500000 : ℝ)*x 1 + (-460475359/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (3394367141/10000000000 : ℝ)^131 ≤ (23937836487059/100000000000000 : ℝ)^99 := by
    have hnat : (3394367141 : ℕ)^131*100000000000000^99 ≤ 23937836487059^99*10000000000^131 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3394367141 10000000000 23937836487059 100000000000000 131 99 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (183359939/312500000 : ℝ)^131 ≤ (24693430465867/50000000000000 : ℝ)^99 := by
    have hnat : (183359939 : ℕ)^131*50000000000000^99 ≤ 24693430465867^99*312500000^131 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      183359939 312500000 24693430465867 50000000000000 131 99 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (460475359/1250000000 : ℝ)^131 ≤ (13337651283397/50000000000000 : ℝ)^99 := by
    have hnat : (460475359 : ℕ)^131*50000000000000^99 ≤ 13337651283397^99*1250000000^131 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      460475359 1250000000 13337651283397 50000000000000 131 99 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (131/32 : ℝ)) 131 99 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(3394367141/10000000000 : ℝ), (183359939/312500000 : ℝ), (-460475359/1250000000 : ℝ)] ![(23937836487059/100000000000000 : ℝ), (24693430465867/50000000000000 : ℝ), (13337651283397/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(3394367141/10000000000 : ℝ)|^131 ≤ (23937836487059/100000000000000 : ℝ)^99
        have hw : |(3394367141/10000000000 : ℝ)|=(3394367141/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(183359939/312500000 : ℝ)|^131 ≤ (24693430465867/50000000000000 : ℝ)^99
        have hw : |(183359939/312500000 : ℝ)|=(183359939/312500000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-460475359/1250000000 : ℝ)|^131 ≤ (13337651283397/50000000000000 : ℝ)^99
        have hw : |(-460475359/1250000000 : ℝ)|=(460475359/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c302078_s0_14 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (131/32 : ℝ)) (x : Fin 3 → ℝ) :
    (-2429124869/10000000000 : ℝ)*x 0 + (2292991009/10000000000 : ℝ)*x 1 + (-76685747/100000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2429124869/10000000000 : ℝ)^131 ≤ (15374725278679/100000000000000 : ℝ)^99 := by
    have hnat : (2429124869 : ℕ)^131*100000000000000^99 ≤ 15374725278679^99*10000000000^131 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2429124869 10000000000 15374725278679 100000000000000 131 99 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2292991009/10000000000 : ℝ)^131 ≤ (44515754613/312500000000 : ℝ)^99 := by
    have hnat : (2292991009 : ℕ)^131*312500000000^99 ≤ 44515754613^99*10000000000^131 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2292991009 10000000000 44515754613 312500000000 131 99 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (76685747/100000000 : ℝ)^131 ≤ (17595058307203/25000000000000 : ℝ)^99 := by
    have hnat : (76685747 : ℕ)^131*25000000000000^99 ≤ 17595058307203^99*100000000^131 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      76685747 100000000 17595058307203 25000000000000 131 99 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (131/32 : ℝ)) 131 99 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-2429124869/10000000000 : ℝ), (2292991009/10000000000 : ℝ), (-76685747/100000000 : ℝ)] ![(15374725278679/100000000000000 : ℝ), (44515754613/312500000000 : ℝ), (17595058307203/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-2429124869/10000000000 : ℝ)|^131 ≤ (15374725278679/100000000000000 : ℝ)^99
        have hw : |(-2429124869/10000000000 : ℝ)|=(2429124869/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2292991009/10000000000 : ℝ)|^131 ≤ (44515754613/312500000000 : ℝ)^99
        have hw : |(2292991009/10000000000 : ℝ)|=(2292991009/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-76685747/100000000 : ℝ)|^131 ≤ (17595058307203/25000000000000 : ℝ)^99
        have hw : |(-76685747/100000000 : ℝ)|=(76685747/100000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c302078_s0_15 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (131/32 : ℝ)) (x : Fin 3 → ℝ) :
    (7062806391/10000000000 : ℝ)*x 0 + (-420468113/1250000000 : ℝ)*x 1 + (-1084094523/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (7062806391/10000000000 : ℝ)^131 ≤ (15779814452893/25000000000000 : ℝ)^99 := by
    have hnat : (7062806391 : ℕ)^131*25000000000000^99 ≤ 15779814452893^99*10000000000^131 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      7062806391 10000000000 15779814452893 25000000000000 131 99 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (420468113/1250000000 : ℝ)^131 ≤ (11826247759857/50000000000000 : ℝ)^99 := by
    have hnat : (420468113 : ℕ)^131*50000000000000^99 ≤ 11826247759857^99*1250000000^131 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      420468113 1250000000 11826247759857 50000000000000 131 99 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1084094523/5000000000 : ℝ)^131 ≤ (3307061662659/25000000000000 : ℝ)^99 := by
    have hnat : (1084094523 : ℕ)^131*25000000000000^99 ≤ 3307061662659^99*5000000000^131 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1084094523 5000000000 3307061662659 25000000000000 131 99 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (131/32 : ℝ)) 131 99 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(7062806391/10000000000 : ℝ), (-420468113/1250000000 : ℝ), (-1084094523/5000000000 : ℝ)] ![(15779814452893/25000000000000 : ℝ), (11826247759857/50000000000000 : ℝ), (3307061662659/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(7062806391/10000000000 : ℝ)|^131 ≤ (15779814452893/25000000000000 : ℝ)^99
        have hw : |(7062806391/10000000000 : ℝ)|=(7062806391/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-420468113/1250000000 : ℝ)|^131 ≤ (11826247759857/50000000000000 : ℝ)^99
        have hw : |(-420468113/1250000000 : ℝ)|=(420468113/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1084094523/5000000000 : ℝ)|^131 ≤ (3307061662659/25000000000000 : ℝ)^99
        have hw : |(-1084094523/5000000000 : ℝ)|=(1084094523/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c302078_s0_16 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (131/32 : ℝ)) (x : Fin 3 → ℝ) :
    (1846299409/5000000000 : ℝ)*x 0 + (6743747777/10000000000 : ℝ)*x 1 + (2246770593/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1846299409/5000000000 : ℝ)^131 ≤ (26759616451159/100000000000000 : ℝ)^99 := by
    have hnat : (1846299409 : ℕ)^131*100000000000000^99 ≤ 26759616451159^99*5000000000^131 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1846299409 5000000000 26759616451159 100000000000000 131 99 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (6743747777/10000000000 : ℝ)^131 ≤ (29687026421581/50000000000000 : ℝ)^99 := by
    have hnat : (6743747777 : ℕ)^131*50000000000000^99 ≤ 29687026421581^99*10000000000^131 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6743747777 10000000000 29687026421581 50000000000000 131 99 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2246770593/10000000000 : ℝ)^131 ≤ (173329133567/1250000000000 : ℝ)^99 := by
    have hnat : (2246770593 : ℕ)^131*1250000000000^99 ≤ 173329133567^99*10000000000^131 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2246770593 10000000000 173329133567 1250000000000 131 99 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (131/32 : ℝ)) 131 99 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1846299409/5000000000 : ℝ), (6743747777/10000000000 : ℝ), (2246770593/10000000000 : ℝ)] ![(26759616451159/100000000000000 : ℝ), (29687026421581/50000000000000 : ℝ), (173329133567/1250000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1846299409/5000000000 : ℝ)|^131 ≤ (26759616451159/100000000000000 : ℝ)^99
        have hw : |(1846299409/5000000000 : ℝ)|=(1846299409/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(6743747777/10000000000 : ℝ)|^131 ≤ (29687026421581/50000000000000 : ℝ)^99
        have hw : |(6743747777/10000000000 : ℝ)|=(6743747777/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2246770593/10000000000 : ℝ)|^131 ≤ (173329133567/1250000000000 : ℝ)^99
        have hw : |(2246770593/10000000000 : ℝ)|=(2246770593/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c302078_s0_20 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (131/32 : ℝ)) (x : Fin 3 → ℝ) :
    (460475359/1250000000 : ℝ)*x 0 + (3394367141/10000000000 : ℝ)*x 1 + (-183359939/312500000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (460475359/1250000000 : ℝ)^131 ≤ (13337651283397/50000000000000 : ℝ)^99 := by
    have hnat : (460475359 : ℕ)^131*50000000000000^99 ≤ 13337651283397^99*1250000000^131 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      460475359 1250000000 13337651283397 50000000000000 131 99 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3394367141/10000000000 : ℝ)^131 ≤ (23937836487059/100000000000000 : ℝ)^99 := by
    have hnat : (3394367141 : ℕ)^131*100000000000000^99 ≤ 23937836487059^99*10000000000^131 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3394367141 10000000000 23937836487059 100000000000000 131 99 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (183359939/312500000 : ℝ)^131 ≤ (24693430465867/50000000000000 : ℝ)^99 := by
    have hnat : (183359939 : ℕ)^131*50000000000000^99 ≤ 24693430465867^99*312500000^131 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      183359939 312500000 24693430465867 50000000000000 131 99 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (131/32 : ℝ)) 131 99 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(460475359/1250000000 : ℝ), (3394367141/10000000000 : ℝ), (-183359939/312500000 : ℝ)] ![(13337651283397/50000000000000 : ℝ), (23937836487059/100000000000000 : ℝ), (24693430465867/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(460475359/1250000000 : ℝ)|^131 ≤ (13337651283397/50000000000000 : ℝ)^99
        have hw : |(460475359/1250000000 : ℝ)|=(460475359/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3394367141/10000000000 : ℝ)|^131 ≤ (23937836487059/100000000000000 : ℝ)^99
        have hw : |(3394367141/10000000000 : ℝ)|=(3394367141/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-183359939/312500000 : ℝ)|^131 ≤ (24693430465867/50000000000000 : ℝ)^99
        have hw : |(-183359939/312500000 : ℝ)|=(183359939/312500000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c302078_s0_21 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (131/32 : ℝ)) (x : Fin 3 → ℝ) :
    (-2246770593/10000000000 : ℝ)*x 0 + (1846299409/5000000000 : ℝ)*x 1 + (-6743747777/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2246770593/10000000000 : ℝ)^131 ≤ (173329133567/1250000000000 : ℝ)^99 := by
    have hnat : (2246770593 : ℕ)^131*1250000000000^99 ≤ 173329133567^99*10000000000^131 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2246770593 10000000000 173329133567 1250000000000 131 99 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1846299409/5000000000 : ℝ)^131 ≤ (26759616451159/100000000000000 : ℝ)^99 := by
    have hnat : (1846299409 : ℕ)^131*100000000000000^99 ≤ 26759616451159^99*5000000000^131 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1846299409 5000000000 26759616451159 100000000000000 131 99 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (6743747777/10000000000 : ℝ)^131 ≤ (29687026421581/50000000000000 : ℝ)^99 := by
    have hnat : (6743747777 : ℕ)^131*50000000000000^99 ≤ 29687026421581^99*10000000000^131 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6743747777 10000000000 29687026421581 50000000000000 131 99 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (131/32 : ℝ)) 131 99 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-2246770593/10000000000 : ℝ), (1846299409/5000000000 : ℝ), (-6743747777/10000000000 : ℝ)] ![(173329133567/1250000000000 : ℝ), (26759616451159/100000000000000 : ℝ), (29687026421581/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-2246770593/10000000000 : ℝ)|^131 ≤ (173329133567/1250000000000 : ℝ)^99
        have hw : |(-2246770593/10000000000 : ℝ)|=(2246770593/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1846299409/5000000000 : ℝ)|^131 ≤ (26759616451159/100000000000000 : ℝ)^99
        have hw : |(1846299409/5000000000 : ℝ)|=(1846299409/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-6743747777/10000000000 : ℝ)|^131 ≤ (29687026421581/50000000000000 : ℝ)^99
        have hw : |(-6743747777/10000000000 : ℝ)|=(6743747777/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c302078_s0_22 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (131/32 : ℝ)) (x : Fin 3 → ℝ) :
    (76685747/100000000 : ℝ)*x 0 + (-2429124869/10000000000 : ℝ)*x 1 + (-2292991009/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (76685747/100000000 : ℝ)^131 ≤ (17595058307203/25000000000000 : ℝ)^99 := by
    have hnat : (76685747 : ℕ)^131*25000000000000^99 ≤ 17595058307203^99*100000000^131 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      76685747 100000000 17595058307203 25000000000000 131 99 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2429124869/10000000000 : ℝ)^131 ≤ (15374725278679/100000000000000 : ℝ)^99 := by
    have hnat : (2429124869 : ℕ)^131*100000000000000^99 ≤ 15374725278679^99*10000000000^131 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2429124869 10000000000 15374725278679 100000000000000 131 99 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2292991009/10000000000 : ℝ)^131 ≤ (44515754613/312500000000 : ℝ)^99 := by
    have hnat : (2292991009 : ℕ)^131*312500000000^99 ≤ 44515754613^99*10000000000^131 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2292991009 10000000000 44515754613 312500000000 131 99 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (131/32 : ℝ)) 131 99 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(76685747/100000000 : ℝ), (-2429124869/10000000000 : ℝ), (-2292991009/10000000000 : ℝ)] ![(17595058307203/25000000000000 : ℝ), (15374725278679/100000000000000 : ℝ), (44515754613/312500000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(76685747/100000000 : ℝ)|^131 ≤ (17595058307203/25000000000000 : ℝ)^99
        have hw : |(76685747/100000000 : ℝ)|=(76685747/100000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2429124869/10000000000 : ℝ)|^131 ≤ (15374725278679/100000000000000 : ℝ)^99
        have hw : |(-2429124869/10000000000 : ℝ)|=(2429124869/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2292991009/10000000000 : ℝ)|^131 ≤ (44515754613/312500000000 : ℝ)^99
        have hw : |(-2292991009/10000000000 : ℝ)|=(2292991009/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c302078_s0_23 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (131/32 : ℝ)) (x : Fin 3 → ℝ) :
    (1084094523/5000000000 : ℝ)*x 0 + (7062806391/10000000000 : ℝ)*x 1 + (420468113/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1084094523/5000000000 : ℝ)^131 ≤ (3307061662659/25000000000000 : ℝ)^99 := by
    have hnat : (1084094523 : ℕ)^131*25000000000000^99 ≤ 3307061662659^99*5000000000^131 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1084094523 5000000000 3307061662659 25000000000000 131 99 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (7062806391/10000000000 : ℝ)^131 ≤ (15779814452893/25000000000000 : ℝ)^99 := by
    have hnat : (7062806391 : ℕ)^131*25000000000000^99 ≤ 15779814452893^99*10000000000^131 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      7062806391 10000000000 15779814452893 25000000000000 131 99 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (420468113/1250000000 : ℝ)^131 ≤ (11826247759857/50000000000000 : ℝ)^99 := by
    have hnat : (420468113 : ℕ)^131*50000000000000^99 ≤ 11826247759857^99*1250000000^131 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      420468113 1250000000 11826247759857 50000000000000 131 99 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (131/32 : ℝ)) 131 99 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1084094523/5000000000 : ℝ), (7062806391/10000000000 : ℝ), (420468113/1250000000 : ℝ)] ![(3307061662659/25000000000000 : ℝ), (15779814452893/25000000000000 : ℝ), (11826247759857/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1084094523/5000000000 : ℝ)|^131 ≤ (3307061662659/25000000000000 : ℝ)^99
        have hw : |(1084094523/5000000000 : ℝ)|=(1084094523/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(7062806391/10000000000 : ℝ)|^131 ≤ (15779814452893/25000000000000 : ℝ)^99
        have hw : |(7062806391/10000000000 : ℝ)|=(7062806391/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(420468113/1250000000 : ℝ)|^131 ≤ (11826247759857/50000000000000 : ℝ)^99
        have hw : |(420468113/1250000000 : ℝ)|=(420468113/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c302078_s0_27 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (131/32 : ℝ)) (x : Fin 3 → ℝ) :
    (183359939/312500000 : ℝ)*x 0 + (460475359/1250000000 : ℝ)*x 1 + (-3394367141/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (183359939/312500000 : ℝ)^131 ≤ (24693430465867/50000000000000 : ℝ)^99 := by
    have hnat : (183359939 : ℕ)^131*50000000000000^99 ≤ 24693430465867^99*312500000^131 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      183359939 312500000 24693430465867 50000000000000 131 99 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (460475359/1250000000 : ℝ)^131 ≤ (13337651283397/50000000000000 : ℝ)^99 := by
    have hnat : (460475359 : ℕ)^131*50000000000000^99 ≤ 13337651283397^99*1250000000^131 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      460475359 1250000000 13337651283397 50000000000000 131 99 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3394367141/10000000000 : ℝ)^131 ≤ (23937836487059/100000000000000 : ℝ)^99 := by
    have hnat : (3394367141 : ℕ)^131*100000000000000^99 ≤ 23937836487059^99*10000000000^131 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3394367141 10000000000 23937836487059 100000000000000 131 99 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (131/32 : ℝ)) 131 99 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(183359939/312500000 : ℝ), (460475359/1250000000 : ℝ), (-3394367141/10000000000 : ℝ)] ![(24693430465867/50000000000000 : ℝ), (13337651283397/50000000000000 : ℝ), (23937836487059/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(183359939/312500000 : ℝ)|^131 ≤ (24693430465867/50000000000000 : ℝ)^99
        have hw : |(183359939/312500000 : ℝ)|=(183359939/312500000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(460475359/1250000000 : ℝ)|^131 ≤ (13337651283397/50000000000000 : ℝ)^99
        have hw : |(460475359/1250000000 : ℝ)|=(460475359/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-3394367141/10000000000 : ℝ)|^131 ≤ (23937836487059/100000000000000 : ℝ)^99
        have hw : |(-3394367141/10000000000 : ℝ)|=(3394367141/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c302078_s1_0 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (131/32 : ℝ)) (x : Fin 3 → ℝ) :
    (-758529841/2000000000 : ℝ)*x 0 + (758529841/2000000000 : ℝ)*x 1 + (-339259427/625000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (758529841/2000000000 : ℝ)^131 ≤ (27723198712167/100000000000000 : ℝ)^99 := by
    have hnat : (758529841 : ℕ)^131*100000000000000^99 ≤ 27723198712167^99*2000000000^131 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      758529841 2000000000 27723198712167 100000000000000 131 99 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (758529841/2000000000 : ℝ)^131 ≤ (27723198712167/100000000000000 : ℝ)^99 := by
    have hnat : (758529841 : ℕ)^131*100000000000000^99 ≤ 27723198712167^99*2000000000^131 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      758529841 2000000000 27723198712167 100000000000000 131 99 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (339259427/625000000 : ℝ)^131 ≤ (44553602547829/100000000000000 : ℝ)^99 := by
    have hnat : (339259427 : ℕ)^131*100000000000000^99 ≤ 44553602547829^99*625000000^131 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      339259427 625000000 44553602547829 100000000000000 131 99 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (131/32 : ℝ)) 131 99 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-758529841/2000000000 : ℝ), (758529841/2000000000 : ℝ), (-339259427/625000000 : ℝ)] ![(27723198712167/100000000000000 : ℝ), (27723198712167/100000000000000 : ℝ), (44553602547829/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-758529841/2000000000 : ℝ)|^131 ≤ (27723198712167/100000000000000 : ℝ)^99
        have hw : |(-758529841/2000000000 : ℝ)|=(758529841/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(758529841/2000000000 : ℝ)|^131 ≤ (27723198712167/100000000000000 : ℝ)^99
        have hw : |(758529841/2000000000 : ℝ)|=(758529841/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-339259427/625000000 : ℝ)|^131 ≤ (44553602547829/100000000000000 : ℝ)^99
        have hw : |(-339259427/625000000 : ℝ)|=(339259427/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c302078_s1_1 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (131/32 : ℝ)) (x : Fin 3 → ℝ) :
    (339259427/625000000 : ℝ)*x 0 + (-758529841/2000000000 : ℝ)*x 1 + (-758529841/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (339259427/625000000 : ℝ)^131 ≤ (44553602547829/100000000000000 : ℝ)^99 := by
    have hnat : (339259427 : ℕ)^131*100000000000000^99 ≤ 44553602547829^99*625000000^131 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      339259427 625000000 44553602547829 100000000000000 131 99 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (758529841/2000000000 : ℝ)^131 ≤ (27723198712167/100000000000000 : ℝ)^99 := by
    have hnat : (758529841 : ℕ)^131*100000000000000^99 ≤ 27723198712167^99*2000000000^131 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      758529841 2000000000 27723198712167 100000000000000 131 99 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (758529841/2000000000 : ℝ)^131 ≤ (27723198712167/100000000000000 : ℝ)^99 := by
    have hnat : (758529841 : ℕ)^131*100000000000000^99 ≤ 27723198712167^99*2000000000^131 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      758529841 2000000000 27723198712167 100000000000000 131 99 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (131/32 : ℝ)) 131 99 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(339259427/625000000 : ℝ), (-758529841/2000000000 : ℝ), (-758529841/2000000000 : ℝ)] ![(44553602547829/100000000000000 : ℝ), (27723198712167/100000000000000 : ℝ), (27723198712167/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(339259427/625000000 : ℝ)|^131 ≤ (44553602547829/100000000000000 : ℝ)^99
        have hw : |(339259427/625000000 : ℝ)|=(339259427/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-758529841/2000000000 : ℝ)|^131 ≤ (27723198712167/100000000000000 : ℝ)^99
        have hw : |(-758529841/2000000000 : ℝ)|=(758529841/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-758529841/2000000000 : ℝ)|^131 ≤ (27723198712167/100000000000000 : ℝ)^99
        have hw : |(-758529841/2000000000 : ℝ)|=(758529841/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c302078_s1_2 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (131/32 : ℝ)) (x : Fin 3 → ℝ) :
    (758529841/2000000000 : ℝ)*x 0 + (339259427/625000000 : ℝ)*x 1 + (758529841/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (758529841/2000000000 : ℝ)^131 ≤ (27723198712167/100000000000000 : ℝ)^99 := by
    have hnat : (758529841 : ℕ)^131*100000000000000^99 ≤ 27723198712167^99*2000000000^131 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      758529841 2000000000 27723198712167 100000000000000 131 99 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (339259427/625000000 : ℝ)^131 ≤ (44553602547829/100000000000000 : ℝ)^99 := by
    have hnat : (339259427 : ℕ)^131*100000000000000^99 ≤ 44553602547829^99*625000000^131 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      339259427 625000000 44553602547829 100000000000000 131 99 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (758529841/2000000000 : ℝ)^131 ≤ (27723198712167/100000000000000 : ℝ)^99 := by
    have hnat : (758529841 : ℕ)^131*100000000000000^99 ≤ 27723198712167^99*2000000000^131 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      758529841 2000000000 27723198712167 100000000000000 131 99 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (131/32 : ℝ)) 131 99 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(758529841/2000000000 : ℝ), (339259427/625000000 : ℝ), (758529841/2000000000 : ℝ)] ![(27723198712167/100000000000000 : ℝ), (44553602547829/100000000000000 : ℝ), (27723198712167/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(758529841/2000000000 : ℝ)|^131 ≤ (27723198712167/100000000000000 : ℝ)^99
        have hw : |(758529841/2000000000 : ℝ)|=(758529841/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(339259427/625000000 : ℝ)|^131 ≤ (44553602547829/100000000000000 : ℝ)^99
        have hw : |(339259427/625000000 : ℝ)|=(339259427/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(758529841/2000000000 : ℝ)|^131 ≤ (27723198712167/100000000000000 : ℝ)^99
        have hw : |(758529841/2000000000 : ℝ)|=(758529841/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c302078_s1_6 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (131/32 : ℝ)) (x : Fin 3 → ℝ) :
    (1089851829/2500000000 : ℝ)*x 0 + (1089851829/2500000000 : ℝ)*x 1 + (-1089851829/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1089851829/2500000000 : ℝ)^131 ≤ (16666666665387/50000000000000 : ℝ)^99 := by
    have hnat : (1089851829 : ℕ)^131*50000000000000^99 ≤ 16666666665387^99*2500000000^131 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1089851829 2500000000 16666666665387 50000000000000 131 99 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1089851829/2500000000 : ℝ)^131 ≤ (16666666665387/50000000000000 : ℝ)^99 := by
    have hnat : (1089851829 : ℕ)^131*50000000000000^99 ≤ 16666666665387^99*2500000000^131 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1089851829 2500000000 16666666665387 50000000000000 131 99 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1089851829/2500000000 : ℝ)^131 ≤ (16666666665387/50000000000000 : ℝ)^99 := by
    have hnat : (1089851829 : ℕ)^131*50000000000000^99 ≤ 16666666665387^99*2500000000^131 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1089851829 2500000000 16666666665387 50000000000000 131 99 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (131/32 : ℝ)) 131 99 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1089851829/2500000000 : ℝ), (1089851829/2500000000 : ℝ), (-1089851829/2500000000 : ℝ)] ![(16666666665387/50000000000000 : ℝ), (16666666665387/50000000000000 : ℝ), (16666666665387/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1089851829/2500000000 : ℝ)|^131 ≤ (16666666665387/50000000000000 : ℝ)^99
        have hw : |(1089851829/2500000000 : ℝ)|=(1089851829/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1089851829/2500000000 : ℝ)|^131 ≤ (16666666665387/50000000000000 : ℝ)^99
        have hw : |(1089851829/2500000000 : ℝ)|=(1089851829/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1089851829/2500000000 : ℝ)|^131 ≤ (16666666665387/50000000000000 : ℝ)^99
        have hw : |(-1089851829/2500000000 : ℝ)|=(1089851829/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_c302078 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (131/32 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (14917/10000 : ℝ) (36753/20000 : ℝ) (4769/6250 : ℝ) X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, true, false], ![true, false, false]]) : False := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : RawLinearData _ _ X N P T := raw_linear_data (by linarith : (1 : ℝ) ≤ p) X hX.raw
  have bounds := raw_linear_data_bounds f (by norm_num)
  have main0 : (4769/6250 : ℝ)*P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.main 0
    change (4769/6250 : ℝ)*P 0 ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order0 : 0 ≤ ((1 : ℝ)*(X 1 2+X 2 2)) ∧ ((1 : ℝ)*(X 1 2+X 2 2)) ≤ ((1 : ℝ)*(X 1 1+X 2 1)) ∧ ((1 : ℝ)*(X 1 1+X 2 1)) ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.ordered 0
    change 0 ≤ ((1 : ℝ)*pair X 0 2) ∧ ((1 : ℝ)*pair X 0 2) ≤ ((1 : ℝ)*pair X 0 1) ∧ ((1 : ℝ)*pair X 0 1) ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main1 : (4769/6250 : ℝ)*P 1 ≤ ((1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.main 1
    change (4769/6250 : ℝ)*P 1 ≤ ((1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order1 : 0 ≤ ((-1 : ℝ)*(X 0 0+X 2 0)) ∧ ((-1 : ℝ)*(X 0 0+X 2 0)) ≤ ((-1 : ℝ)*(X 0 2+X 2 2)) ∧ ((-1 : ℝ)*(X 0 2+X 2 2)) ≤ ((1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.ordered 1
    change 0 ≤ ((-1 : ℝ)*pair X 1 0) ∧ ((-1 : ℝ)*pair X 1 0) ≤ ((-1 : ℝ)*pair X 1 2) ∧ ((-1 : ℝ)*pair X 1 2) ≤ ((1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main2 : (4769/6250 : ℝ)*P 2 ≤ ((-1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.main 2
    change (4769/6250 : ℝ)*P 2 ≤ ((-1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order2 : 0 ≤ ((-1 : ℝ)*(X 0 1+X 1 1)) ∧ ((-1 : ℝ)*(X 0 1+X 1 1)) ≤ ((1 : ℝ)*(X 0 0+X 1 0)) ∧ ((1 : ℝ)*(X 0 0+X 1 0)) ≤ ((-1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.ordered 2
    change 0 ≤ ((-1 : ℝ)*pair X 2 1) ∧ ((-1 : ℝ)*pair X 2 1) ≤ ((1 : ℝ)*pair X 2 0) ∧ ((1 : ℝ)*pair X 2 0) ≤ ((-1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have base12 : ((-1 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    linarith only [(f.coord 0 2).1]
  have base33 : ((-1 : ℝ)*N 1+(-1 : ℝ)*N 2+(1 : ℝ)*P 0) ≤ (0 : ℝ) := by
    linarith only [f.Ptriangle 0,f.sum]
  have base39 : ((-1 : ℝ)*X 1 2+(-1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order0.1]
  have base40 : ((-1 : ℝ)*X 1 1+(1 : ℝ)*X 1 2+(-1 : ℝ)*X 2 1+(1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order0.2.1]
  have base49 : ((1 : ℝ)*X 0 0+(1 : ℝ)*X 2 0) ≤ (0 : ℝ) := by
    linarith only [order1.1]
  have base50 : ((-1 : ℝ)*X 0 0+(1 : ℝ)*X 0 2+(-1 : ℝ)*X 2 0+(1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order1.2.1]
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
  have s0_pow0 : (1 : ℝ) ^ (65/16 : ℝ) ≤ (1 : ℝ) := by
    have hpowers : (1 : ℝ)^65 ≤ (1 : ℝ)^16 := by
      have hnat : (1 : ℕ)^65*1^16 ≤ 1^16*1^65 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        1 1 1 1 65 16 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (1 : ℝ)) (X := (1 : ℝ)) (by norm_num) (by norm_num) 65 16 (by norm_num) hpowers
    exact h
  have s0_corner0a : (2 : ℝ) ≤ (11860409697374323/10000000000000000 : ℝ) ^ (65/16 : ℝ) := by
    have hpowers : (2 : ℝ)^16 ≤ (11860409697374323/10000000000000000 : ℝ)^65 := by
      have hnat : (2 : ℕ)^16*10000000000000000^65 ≤ 11860409697374323^65*1^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2 1 11860409697374323 10000000000000000 16 65 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (11860409697374323/10000000000000000 : ℝ)) (X := (2 : ℝ)) (by norm_num) 65 16 (by norm_num) hpowers
    exact h
  have s0_corner0b : (3 : ℝ) ≤ (655262382052683/500000000000000 : ℝ) ^ (65/16 : ℝ) := by
    have hpowers : (3 : ℝ)^16 ≤ (655262382052683/500000000000000 : ℝ)^65 := by
      have hnat : (3 : ℕ)^16*500000000000000^65 ≤ 655262382052683^65*1^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        3 1 655262382052683 500000000000000 16 65 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (655262382052683/500000000000000 : ℝ)) (X := (3 : ℝ)) (by norm_num) 65 16 (by norm_num) hpowers
    exact h
  have major_s0_0 : P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0))+(1860409697374323/10000000000000000 : ℝ)*((1 : ℝ)*(X 1 1+X 2 1))+(1244837943679337/10000000000000000 : ℝ)*((1 : ℝ)*(X 1 2+X 2 2)) := by
    have hh := chart_majorant (a := (65/16 : ℝ)) (rho := (1 : ℝ)) (alpha := (1860409697374323/10000000000000000 : ℝ)) (beta := (1244837943679337/10000000000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s0_pow0,s0_corner0a]) (by linarith only [s0_pow0,s0_corner0b])
      X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, true, false], ![true, false, false]] hX 0 (by
        change ((1 : ℝ)*pair X 0 1) ≤ (1 : ℝ)*((1 : ℝ)*pair X 0 0)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [order0.2.2])
    change lpNorm p (pair X 0) ≤ ((1 : ℝ)*pair X 0 0)+(1860409697374323/10000000000000000 : ℝ)*((1 : ℝ)*pair X 0 1)+(1244837943679337/10000000000000000 : ℝ)*((1 : ℝ)*pair X 0 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s0_pow1 : (1 : ℝ) ^ (65/16 : ℝ) ≤ (1 : ℝ) := by
    have hpowers : (1 : ℝ)^65 ≤ (1 : ℝ)^16 := by
      have hnat : (1 : ℕ)^65*1^16 ≤ 1^16*1^65 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        1 1 1 1 65 16 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (1 : ℝ)) (X := (1 : ℝ)) (by norm_num) (by norm_num) 65 16 (by norm_num) hpowers
    exact h
  have s0_corner1a : (2 : ℝ) ≤ (11860409697374323/10000000000000000 : ℝ) ^ (65/16 : ℝ) := by
    have hpowers : (2 : ℝ)^16 ≤ (11860409697374323/10000000000000000 : ℝ)^65 := by
      have hnat : (2 : ℕ)^16*10000000000000000^65 ≤ 11860409697374323^65*1^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2 1 11860409697374323 10000000000000000 16 65 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (11860409697374323/10000000000000000 : ℝ)) (X := (2 : ℝ)) (by norm_num) 65 16 (by norm_num) hpowers
    exact h
  have s0_corner1b : (3 : ℝ) ≤ (655262382052683/500000000000000 : ℝ) ^ (65/16 : ℝ) := by
    have hpowers : (3 : ℝ)^16 ≤ (655262382052683/500000000000000 : ℝ)^65 := by
      have hnat : (3 : ℕ)^16*500000000000000^65 ≤ 655262382052683^65*1^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        3 1 655262382052683 500000000000000 16 65 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (655262382052683/500000000000000 : ℝ)) (X := (3 : ℝ)) (by norm_num) 65 16 (by norm_num) hpowers
    exact h
  have major_s0_1 : P 1 ≤ ((1 : ℝ)*(X 0 1+X 2 1))+(1860409697374323/10000000000000000 : ℝ)*((-1 : ℝ)*(X 0 2+X 2 2))+(1244837943679337/10000000000000000 : ℝ)*((-1 : ℝ)*(X 0 0+X 2 0)) := by
    have hh := chart_majorant (a := (65/16 : ℝ)) (rho := (1 : ℝ)) (alpha := (1860409697374323/10000000000000000 : ℝ)) (beta := (1244837943679337/10000000000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s0_pow1,s0_corner1a]) (by linarith only [s0_pow1,s0_corner1b])
      X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, true, false], ![true, false, false]] hX 1 (by
        change ((-1 : ℝ)*pair X 1 2) ≤ (1 : ℝ)*((1 : ℝ)*pair X 1 1)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [order1.2.2])
    change lpNorm p (pair X 1) ≤ ((1 : ℝ)*pair X 1 1)+(1860409697374323/10000000000000000 : ℝ)*((-1 : ℝ)*pair X 1 2)+(1244837943679337/10000000000000000 : ℝ)*((-1 : ℝ)*pair X 1 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s0_pow2 : (1 : ℝ) ^ (65/16 : ℝ) ≤ (1 : ℝ) := by
    have hpowers : (1 : ℝ)^65 ≤ (1 : ℝ)^16 := by
      have hnat : (1 : ℕ)^65*1^16 ≤ 1^16*1^65 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        1 1 1 1 65 16 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (1 : ℝ)) (X := (1 : ℝ)) (by norm_num) (by norm_num) 65 16 (by norm_num) hpowers
    exact h
  have s0_corner2a : (2 : ℝ) ≤ (11860409697374323/10000000000000000 : ℝ) ^ (65/16 : ℝ) := by
    have hpowers : (2 : ℝ)^16 ≤ (11860409697374323/10000000000000000 : ℝ)^65 := by
      have hnat : (2 : ℕ)^16*10000000000000000^65 ≤ 11860409697374323^65*1^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2 1 11860409697374323 10000000000000000 16 65 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (11860409697374323/10000000000000000 : ℝ)) (X := (2 : ℝ)) (by norm_num) 65 16 (by norm_num) hpowers
    exact h
  have s0_corner2b : (3 : ℝ) ≤ (655262382052683/500000000000000 : ℝ) ^ (65/16 : ℝ) := by
    have hpowers : (3 : ℝ)^16 ≤ (655262382052683/500000000000000 : ℝ)^65 := by
      have hnat : (3 : ℕ)^16*500000000000000^65 ≤ 655262382052683^65*1^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        3 1 655262382052683 500000000000000 16 65 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (655262382052683/500000000000000 : ℝ)) (X := (3 : ℝ)) (by norm_num) 65 16 (by norm_num) hpowers
    exact h
  have major_s0_2 : P 2 ≤ ((-1 : ℝ)*(X 0 2+X 1 2))+(1860409697374323/10000000000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 1 0))+(1244837943679337/10000000000000000 : ℝ)*((-1 : ℝ)*(X 0 1+X 1 1)) := by
    have hh := chart_majorant (a := (65/16 : ℝ)) (rho := (1 : ℝ)) (alpha := (1860409697374323/10000000000000000 : ℝ)) (beta := (1244837943679337/10000000000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s0_pow2,s0_corner2a]) (by linarith only [s0_pow2,s0_corner2b])
      X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, true, false], ![true, false, false]] hX 2 (by
        change ((1 : ℝ)*pair X 2 0) ≤ (1 : ℝ)*((-1 : ℝ)*pair X 2 2)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [order2.2.2])
    change lpNorm p (pair X 2) ≤ ((-1 : ℝ)*pair X 2 2)+(1860409697374323/10000000000000000 : ℝ)*((1 : ℝ)*pair X 2 0)+(1244837943679337/10000000000000000 : ℝ)*((-1 : ℝ)*pair X 2 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have sp_s0_0 : ((-30407687/100000000 : ℝ)*X 0 0+(30407687/100000000 : ℝ)*X 0 1+(-1669512237/2500000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c302078_s0_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_1 : ((1669512237/2500000000 : ℝ)*X 1 0+(-30407687/100000000 : ℝ)*X 1 1+(-30407687/100000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c302078_s0_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_2 : ((30407687/100000000 : ℝ)*X 2 0+(1669512237/2500000000 : ℝ)*X 2 1+(30407687/100000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c302078_s0_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_7 : ((-420468113/1250000000 : ℝ)*X 0 0+(1084094523/5000000000 : ℝ)*X 0 1+(-7062806391/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c302078_s0_7 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_8 : ((6743747777/10000000000 : ℝ)*X 1 0+(-2246770593/10000000000 : ℝ)*X 1 1+(-1846299409/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c302078_s0_8 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_9 : ((2292991009/10000000000 : ℝ)*X 2 0+(76685747/100000000 : ℝ)*X 2 1+(2429124869/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c302078_s0_9 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_13 : ((3394367141/10000000000 : ℝ)*X 0 0+(183359939/312500000 : ℝ)*X 0 1+(-460475359/1250000000 : ℝ)*X 0 2+(3394367141/10000000000 : ℝ)*X 1 0+(183359939/312500000 : ℝ)*X 1 1+(-460475359/1250000000 : ℝ)*X 1 2+(3394367141/10000000000 : ℝ)*X 2 0+(183359939/312500000 : ℝ)*X 2 1+(-460475359/1250000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c302078_s0_13 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_14 : ((-2429124869/10000000000 : ℝ)*X 0 0+(2292991009/10000000000 : ℝ)*X 0 1+(-76685747/100000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c302078_s0_14 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_15 : ((7062806391/10000000000 : ℝ)*X 1 0+(-420468113/1250000000 : ℝ)*X 1 1+(-1084094523/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c302078_s0_15 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_16 : ((1846299409/5000000000 : ℝ)*X 2 0+(6743747777/10000000000 : ℝ)*X 2 1+(2246770593/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c302078_s0_16 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_20 : ((460475359/1250000000 : ℝ)*X 0 0+(3394367141/10000000000 : ℝ)*X 0 1+(-183359939/312500000 : ℝ)*X 0 2+(460475359/1250000000 : ℝ)*X 1 0+(3394367141/10000000000 : ℝ)*X 1 1+(-183359939/312500000 : ℝ)*X 1 2+(460475359/1250000000 : ℝ)*X 2 0+(3394367141/10000000000 : ℝ)*X 2 1+(-183359939/312500000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c302078_s0_20 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_21 : ((-2246770593/10000000000 : ℝ)*X 0 0+(1846299409/5000000000 : ℝ)*X 0 1+(-6743747777/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c302078_s0_21 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_22 : ((76685747/100000000 : ℝ)*X 1 0+(-2429124869/10000000000 : ℝ)*X 1 1+(-2292991009/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c302078_s0_22 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_23 : ((1084094523/5000000000 : ℝ)*X 2 0+(7062806391/10000000000 : ℝ)*X 2 1+(420468113/1250000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c302078_s0_23 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_27 : ((183359939/312500000 : ℝ)*X 0 0+(460475359/1250000000 : ℝ)*X 0 1+(-3394367141/10000000000 : ℝ)*X 0 2+(183359939/312500000 : ℝ)*X 1 0+(460475359/1250000000 : ℝ)*X 1 1+(-3394367141/10000000000 : ℝ)*X 1 2+(183359939/312500000 : ℝ)*X 2 0+(460475359/1250000000 : ℝ)*X 2 1+(-3394367141/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c302078_s0_27 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have ratio_s0_0 : (0 : ℝ) ≤ ((5449/20000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(5449/20000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (158517004446557151/10000000000000000000000 : ℝ) := by norm_num
    linear_combination (121256858121/200000000000 : ℝ)*(base39) + (154921985041/125000000000 : ℝ)*(base49) + (854363024561/1000000000000 : ℝ)*(base59) + (6565839/1000000000000 : ℝ)*(base60) + (881313350877/200000000000 : ℝ)*(major_s0_0) + (881313350877/200000000000 : ℝ)*(major_s0_1) + (881313350877/200000000000 : ℝ)*(major_s0_2) + (16198289/200000000000 : ℝ)*(sp_s0_0) + (5858876854691/1000000000000 : ℝ)*(sp_s0_7) + (5859071273477/1000000000000 : ℝ)*(sp_s0_8) + (2929518184083/500000000000 : ℝ)*(sp_s0_9) + (738514237847/250000000000 : ℝ)*(sp_s0_13) + (113427341/1000000000000 : ℝ)*(sp_s0_14) + (3490531/100000000000 : ℝ)*(sp_s0_23) + (738514237847/250000000000 : ℝ)*(f.failure) + (5859071273477/1000000000000 : ℝ)*(f.sum) + (290670705301361/1000000000000000000000000000 : ℝ)*base63 + (254716651528549/2000000000000000000000000000 : ℝ)*base64 + (932296106068729/2000000000000000000000000000 : ℝ)*base67 + (797758758068729/2000000000000000000000000000 : ℝ)*base68 + (103290050501361/1000000000000000000000000000 : ℝ)*base71 + (1591441160128549/2000000000000000000000000000 : ℝ)*base73 + (428787051871451/2000000000000000000000000000 : ℝ)*base75 + (396214302531271/2000000000000000000000000000 : ℝ)*base77 + (777613657398639/1000000000000000000000000000 : ℝ)*base79 + (1/1000000000000 : ℝ)*base84 + (1199/2500000000000000 : ℝ)*base87 + (1199/2500000000000000 : ℝ)*base89 + (1199/2500000000000000 : ℝ)*base91 + hcertificate_margin
  have ratio_s0_1 : (0 : ℝ) ≤ ((5449/20000 : ℝ)*X 0 1+(1 : ℝ)*X 0 2+(5449/20000 : ℝ)*X 2 1+(1 : ℝ)*X 2 2) := by
    have hcertificate_margin : (0 : ℝ) ≤ (158517004446557151/10000000000000000000000 : ℝ) := by norm_num
    linear_combination (854363024561/1000000000000 : ℝ)*(base39) + (6565839/1000000000000 : ℝ)*(base40) + (121256858121/200000000000 : ℝ)*(base49) + (154921985041/125000000000 : ℝ)*(base59) + (881313350877/200000000000 : ℝ)*(major_s0_0) + (881313350877/200000000000 : ℝ)*(major_s0_1) + (881313350877/200000000000 : ℝ)*(major_s0_2) + (16198289/200000000000 : ℝ)*(sp_s0_1) + (3490531/100000000000 : ℝ)*(sp_s0_7) + (2929518184083/500000000000 : ℝ)*(sp_s0_14) + (5858876854691/1000000000000 : ℝ)*(sp_s0_15) + (5859071273477/1000000000000 : ℝ)*(sp_s0_16) + (738514237847/250000000000 : ℝ)*(sp_s0_20) + (113427341/1000000000000 : ℝ)*(sp_s0_22) + (738514237847/250000000000 : ℝ)*(f.failure) + (5859071273477/1000000000000 : ℝ)*(f.sum) + (777613657398639/1000000000000000000000000000 : ℝ)*base62 + (428787051871451/2000000000000000000000000000 : ℝ)*base65 + (396214302531271/2000000000000000000000000000 : ℝ)*base66 + (932296106068729/2000000000000000000000000000 : ℝ)*base68 + (290670705301361/1000000000000000000000000000 : ℝ)*base71 + (254716651528549/2000000000000000000000000000 : ℝ)*base73 + (1591441160128549/2000000000000000000000000000 : ℝ)*base74 + (797758758068729/2000000000000000000000000000 : ℝ)*base76 + (103290050501361/1000000000000000000000000000 : ℝ)*base78 + (1/1000000000000 : ℝ)*base80 + (1199/2500000000000000 : ℝ)*base87 + (1199/2500000000000000 : ℝ)*base89 + (1199/2500000000000000 : ℝ)*base91 + hcertificate_margin
  have ratio_s0_2 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-5449/20000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-5449/20000 : ℝ)*X 1 2) := by
    have hcertificate_margin : (0 : ℝ) ≤ (158517004446557151/10000000000000000000000 : ℝ) := by norm_num
    linear_combination (154921985041/125000000000 : ℝ)*(base39) + (854363024561/1000000000000 : ℝ)*(base49) + (6565839/1000000000000 : ℝ)*(base50) + (121256858121/200000000000 : ℝ)*(base59) + (881313350877/200000000000 : ℝ)*(major_s0_0) + (881313350877/200000000000 : ℝ)*(major_s0_1) + (881313350877/200000000000 : ℝ)*(major_s0_2) + (16198289/200000000000 : ℝ)*(sp_s0_2) + (113427341/1000000000000 : ℝ)*(sp_s0_9) + (3490531/100000000000 : ℝ)*(sp_s0_15) + (5859071273477/1000000000000 : ℝ)*(sp_s0_21) + (2929518184083/500000000000 : ℝ)*(sp_s0_22) + (5858876854691/1000000000000 : ℝ)*(sp_s0_23) + (738514237847/250000000000 : ℝ)*(sp_s0_27) + (738514237847/250000000000 : ℝ)*(f.failure) + (5859071273477/1000000000000 : ℝ)*(f.sum) + (103290050501361/1000000000000000000000000000 : ℝ)*base63 + (1591441160128549/2000000000000000000000000000 : ℝ)*base64 + (797758758068729/2000000000000000000000000000 : ℝ)*base67 + (396214302531271/2000000000000000000000000000 : ℝ)*base69 + (777613657398639/1000000000000000000000000000 : ℝ)*base70 + (428787051871451/2000000000000000000000000000 : ℝ)*base72 + (254716651528549/2000000000000000000000000000 : ℝ)*base74 + (932296106068729/2000000000000000000000000000 : ℝ)*base76 + (290670705301361/1000000000000000000000000000 : ℝ)*base78 + (1/1000000000000 : ℝ)*base82 + (1199/2500000000000000 : ℝ)*base87 + (1199/2500000000000000 : ℝ)*base89 + (1199/2500000000000000 : ℝ)*base91 + hcertificate_margin
  have s1_pow0 : (5449/20000 : ℝ) ^ (65/16 : ℝ) ≤ (25399354469300199/5000000000000000000 : ℝ) := by
    have hpowers : (5449/20000 : ℝ)^65 ≤ (25399354469300199/5000000000000000000 : ℝ)^16 := by
      have hnat : (5449 : ℕ)^65*5000000000000000000^16 ≤ 25399354469300199^16*20000^65 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        5449 20000 25399354469300199 5000000000000000000 65 16 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (5449/20000 : ℝ)) (X := (25399354469300199/5000000000000000000 : ℝ)) (by norm_num) (by norm_num) 65 16 (by norm_num) hpowers
    exact h
  have s1_corner0a : (5025399354469300199/5000000000000000000 : ℝ) ≤ (10012480426204343/10000000000000000 : ℝ) ^ (65/16 : ℝ) := by
    have hpowers : (5025399354469300199/5000000000000000000 : ℝ)^16 ≤ (10012480426204343/10000000000000000 : ℝ)^65 := by
      have hnat : (5025399354469300199 : ℕ)^16*10000000000000000^65 ≤ 10012480426204343^65*5000000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        5025399354469300199 5000000000000000000 10012480426204343 10000000000000000 16 65 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10012480426204343/10000000000000000 : ℝ)) (X := (5025399354469300199/5000000000000000000 : ℝ)) (by norm_num) 65 16 (by norm_num) hpowers
    exact h
  have s1_corner0b : (2525399354469300199/2500000000000000000 : ℝ) ≤ (10024913391101707/10000000000000000 : ℝ) ^ (65/16 : ℝ) := by
    have hpowers : (2525399354469300199/2500000000000000000 : ℝ)^16 ≤ (10024913391101707/10000000000000000 : ℝ)^65 := by
      have hnat : (2525399354469300199 : ℕ)^16*10000000000000000^65 ≤ 10024913391101707^65*2500000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2525399354469300199 2500000000000000000 10024913391101707 10000000000000000 16 65 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10024913391101707/10000000000000000 : ℝ)) (X := (2525399354469300199/2500000000000000000 : ℝ)) (by norm_num) 65 16 (by norm_num) hpowers
    exact h
  have major_s1_0 : P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0))+(12480426204343/2724500000000000 : ℝ)*((1 : ℝ)*(X 1 1+X 2 1))+(3108241224341/681125000000000 : ℝ)*((1 : ℝ)*(X 1 2+X 2 2)) := by
    have hh := chart_majorant (a := (65/16 : ℝ)) (rho := (5449/20000 : ℝ)) (alpha := (12480426204343/2724500000000000 : ℝ)) (beta := (3108241224341/681125000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s1_pow0,s1_corner0a]) (by linarith only [s1_pow0,s1_corner0b])
      X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, true, false], ![true, false, false]] hX 0 (by
        change ((1 : ℝ)*pair X 0 1) ≤ (5449/20000 : ℝ)*((1 : ℝ)*pair X 0 0)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s0_0])
    change lpNorm p (pair X 0) ≤ ((1 : ℝ)*pair X 0 0)+(12480426204343/2724500000000000 : ℝ)*((1 : ℝ)*pair X 0 1)+(3108241224341/681125000000000 : ℝ)*((1 : ℝ)*pair X 0 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s1_pow1 : (5449/20000 : ℝ) ^ (65/16 : ℝ) ≤ (25399354469300199/5000000000000000000 : ℝ) := by
    have hpowers : (5449/20000 : ℝ)^65 ≤ (25399354469300199/5000000000000000000 : ℝ)^16 := by
      have hnat : (5449 : ℕ)^65*5000000000000000000^16 ≤ 25399354469300199^16*20000^65 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        5449 20000 25399354469300199 5000000000000000000 65 16 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (5449/20000 : ℝ)) (X := (25399354469300199/5000000000000000000 : ℝ)) (by norm_num) (by norm_num) 65 16 (by norm_num) hpowers
    exact h
  have s1_corner1a : (5025399354469300199/5000000000000000000 : ℝ) ≤ (10012480426204343/10000000000000000 : ℝ) ^ (65/16 : ℝ) := by
    have hpowers : (5025399354469300199/5000000000000000000 : ℝ)^16 ≤ (10012480426204343/10000000000000000 : ℝ)^65 := by
      have hnat : (5025399354469300199 : ℕ)^16*10000000000000000^65 ≤ 10012480426204343^65*5000000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        5025399354469300199 5000000000000000000 10012480426204343 10000000000000000 16 65 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10012480426204343/10000000000000000 : ℝ)) (X := (5025399354469300199/5000000000000000000 : ℝ)) (by norm_num) 65 16 (by norm_num) hpowers
    exact h
  have s1_corner1b : (2525399354469300199/2500000000000000000 : ℝ) ≤ (10024913391101707/10000000000000000 : ℝ) ^ (65/16 : ℝ) := by
    have hpowers : (2525399354469300199/2500000000000000000 : ℝ)^16 ≤ (10024913391101707/10000000000000000 : ℝ)^65 := by
      have hnat : (2525399354469300199 : ℕ)^16*10000000000000000^65 ≤ 10024913391101707^65*2500000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2525399354469300199 2500000000000000000 10024913391101707 10000000000000000 16 65 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10024913391101707/10000000000000000 : ℝ)) (X := (2525399354469300199/2500000000000000000 : ℝ)) (by norm_num) 65 16 (by norm_num) hpowers
    exact h
  have major_s1_1 : P 1 ≤ ((1 : ℝ)*(X 0 1+X 2 1))+(12480426204343/2724500000000000 : ℝ)*((-1 : ℝ)*(X 0 2+X 2 2))+(3108241224341/681125000000000 : ℝ)*((-1 : ℝ)*(X 0 0+X 2 0)) := by
    have hh := chart_majorant (a := (65/16 : ℝ)) (rho := (5449/20000 : ℝ)) (alpha := (12480426204343/2724500000000000 : ℝ)) (beta := (3108241224341/681125000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s1_pow1,s1_corner1a]) (by linarith only [s1_pow1,s1_corner1b])
      X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, true, false], ![true, false, false]] hX 1 (by
        change ((-1 : ℝ)*pair X 1 2) ≤ (5449/20000 : ℝ)*((1 : ℝ)*pair X 1 1)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s0_1])
    change lpNorm p (pair X 1) ≤ ((1 : ℝ)*pair X 1 1)+(12480426204343/2724500000000000 : ℝ)*((-1 : ℝ)*pair X 1 2)+(3108241224341/681125000000000 : ℝ)*((-1 : ℝ)*pair X 1 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s1_pow2 : (5449/20000 : ℝ) ^ (65/16 : ℝ) ≤ (25399354469300199/5000000000000000000 : ℝ) := by
    have hpowers : (5449/20000 : ℝ)^65 ≤ (25399354469300199/5000000000000000000 : ℝ)^16 := by
      have hnat : (5449 : ℕ)^65*5000000000000000000^16 ≤ 25399354469300199^16*20000^65 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        5449 20000 25399354469300199 5000000000000000000 65 16 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (5449/20000 : ℝ)) (X := (25399354469300199/5000000000000000000 : ℝ)) (by norm_num) (by norm_num) 65 16 (by norm_num) hpowers
    exact h
  have s1_corner2a : (5025399354469300199/5000000000000000000 : ℝ) ≤ (10012480426204343/10000000000000000 : ℝ) ^ (65/16 : ℝ) := by
    have hpowers : (5025399354469300199/5000000000000000000 : ℝ)^16 ≤ (10012480426204343/10000000000000000 : ℝ)^65 := by
      have hnat : (5025399354469300199 : ℕ)^16*10000000000000000^65 ≤ 10012480426204343^65*5000000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        5025399354469300199 5000000000000000000 10012480426204343 10000000000000000 16 65 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10012480426204343/10000000000000000 : ℝ)) (X := (5025399354469300199/5000000000000000000 : ℝ)) (by norm_num) 65 16 (by norm_num) hpowers
    exact h
  have s1_corner2b : (2525399354469300199/2500000000000000000 : ℝ) ≤ (10024913391101707/10000000000000000 : ℝ) ^ (65/16 : ℝ) := by
    have hpowers : (2525399354469300199/2500000000000000000 : ℝ)^16 ≤ (10024913391101707/10000000000000000 : ℝ)^65 := by
      have hnat : (2525399354469300199 : ℕ)^16*10000000000000000^65 ≤ 10024913391101707^65*2500000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2525399354469300199 2500000000000000000 10024913391101707 10000000000000000 16 65 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10024913391101707/10000000000000000 : ℝ)) (X := (2525399354469300199/2500000000000000000 : ℝ)) (by norm_num) 65 16 (by norm_num) hpowers
    exact h
  have major_s1_2 : P 2 ≤ ((-1 : ℝ)*(X 0 2+X 1 2))+(12480426204343/2724500000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 1 0))+(3108241224341/681125000000000 : ℝ)*((-1 : ℝ)*(X 0 1+X 1 1)) := by
    have hh := chart_majorant (a := (65/16 : ℝ)) (rho := (5449/20000 : ℝ)) (alpha := (12480426204343/2724500000000000 : ℝ)) (beta := (3108241224341/681125000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s1_pow2,s1_corner2a]) (by linarith only [s1_pow2,s1_corner2b])
      X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, true, false], ![true, false, false]] hX 2 (by
        change ((1 : ℝ)*pair X 2 0) ≤ (5449/20000 : ℝ)*((-1 : ℝ)*pair X 2 2)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s0_2])
    change lpNorm p (pair X 2) ≤ ((-1 : ℝ)*pair X 2 2)+(12480426204343/2724500000000000 : ℝ)*((1 : ℝ)*pair X 2 0)+(3108241224341/681125000000000 : ℝ)*((-1 : ℝ)*pair X 2 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have sp_s1_0 : ((-758529841/2000000000 : ℝ)*X 0 0+(758529841/2000000000 : ℝ)*X 0 1+(-339259427/625000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c302078_s1_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_1 : ((339259427/625000000 : ℝ)*X 1 0+(-758529841/2000000000 : ℝ)*X 1 1+(-758529841/2000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c302078_s1_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_2 : ((758529841/2000000000 : ℝ)*X 2 0+(339259427/625000000 : ℝ)*X 2 1+(758529841/2000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c302078_s1_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_6 : ((1089851829/2500000000 : ℝ)*X 0 0+(1089851829/2500000000 : ℝ)*X 0 1+(-1089851829/2500000000 : ℝ)*X 0 2+(1089851829/2500000000 : ℝ)*X 1 0+(1089851829/2500000000 : ℝ)*X 1 1+(-1089851829/2500000000 : ℝ)*X 1 2+(1089851829/2500000000 : ℝ)*X 2 0+(1089851829/2500000000 : ℝ)*X 2 1+(-1089851829/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c302078_s1_6 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have hsep : (-29751/5000 : ℝ) < ((-14917/10000 : ℝ)*P 0+(-14917/10000 : ℝ)*P 1+(-14917/10000 : ℝ)*P 2+(1 : ℝ)*T) := by
    have hcertificate_margin : (-29751/5000 : ℝ) < (-1600010724572369464085030991/272450000000000000000000000 : ℝ) := by norm_num
    linear_combination (1/10000000000 : ℝ)*(base12) + (353/1000000000000 : ℝ)*(base33) + (306518654359/1000000000000 : ℝ)*(base39) + (306518654483/1000000000000 : ℝ)*(base49) + (201/1000000000000 : ℝ)*(base50) + (30651865451/100000000000 : ℝ)*(base59) + (1491699999647/1000000000000 : ℝ)*(major_s1_0) + (14917/10000 : ℝ)*(major_s1_1) + (1491700000077/1000000000000 : ℝ)*(major_s1_2) + (1957558846219/1000000000000 : ℝ)*(sp_s1_0) + (78302353873/40000000000 : ℝ)*(sp_s1_1) + (30586856967/15625000000 : ℝ)*(sp_s1_2) + (1 : ℝ)*(sp_s1_6) + (978779423121/500000000000 : ℝ)*(f.sum) + (1978979343827161/2724500000000000000000000000 : ℝ)*base63 + (21685338405111/1362250000000000000000000000 : ℝ)*base65 + (348497435663/3405625000000000000000000 : ℝ)*base66 + (2341682923905845589/2724500000000000000000000000 : ℝ)*base68 + (653266975626143/2724500000000000000000000000 : ℝ)*base71 + (195668192956621/1362250000000000000000000000 : ℝ)*base72 + (153932331097/170281250000000000000000 : ℝ)*base75 + (428006271447721/2724500000000000000000000000 : ℝ)*base77 + (305028702804373/681125000000000000000000000 : ℝ)*base78 + (77/1000000000000 : ℝ)*base81 + (117/125000000000 : ℝ)*base83 + (1/1000000000000 : ℝ)*base84 + (77/1000000000000 : ℝ)*base90 + hcertificate_margin
  linarith only [hsep,f.failure]

end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4
theorem coarse_distinct_p002_b033 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (131/32 : ℝ))
    (c : Fin 88) (hlo : 78 ≤ c.val) (hhi : c.val < 79)
    (hn63 : c ≠ 63) (hn87 : c ≠ 87)
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (14917/10000 : ℝ) (36753/20000 : ℝ) (4769/6250 : ℝ) X (distinctOrders c) (distinctSigns c)) : False := by
  have hc : c=78 := by omega
  rcases hc with rfl
  · exact collision_c302078 p hpa (by linarith only [hpb]) X hX

end HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem solution (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (131/32 : ℝ))
    (c : Fin 88) (hlo : 78 ≤ c.val) (hhi : c.val < 79)
    (hn63 : c ≠ 63) (hn87 : c ≠ 87)
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (14917/10000 : ℝ) (36753/20000 : ℝ) (4769/6250 : ℝ) X (distinctOrders c) (distinctSigns c)) : False := by
  exact HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p002_b033 p hpa hpb c hlo hhi hn63 hn87 X hX

#print axioms solution
