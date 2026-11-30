-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p009_b032
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T22:01:46.888377+00:00
-- url     : https://prove2.me/submissions/4a460333-5a76-4efb-ad58-feff5324dea6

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
theorem collision_support_c309070_s0_0 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ)) (x : Fin 3 → ℝ) :
    (-1047235059/5000000000 : ℝ)*x 0 + (-2138697351/5000000000 : ℝ)*x 1 + (-6177770713/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1047235059/5000000000 : ℝ)^35 ≤ (13179864923441/100000000000000 : ℝ)^27 := by
    have hnat : (1047235059 : ℕ)^35*100000000000000^27 ≤ 13179864923441^27*5000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1047235059 5000000000 13179864923441 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2138697351/5000000000 : ℝ)^35 ≤ (3325822965063/10000000000000 : ℝ)^27 := by
    have hnat : (2138697351 : ℕ)^35*10000000000000^27 ≤ 3325822965063^27*5000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2138697351 5000000000 3325822965063 10000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (6177770713/10000000000 : ℝ)^35 ≤ (267809527071/500000000000 : ℝ)^27 := by
    have hnat : (6177770713 : ℕ)^35*500000000000^27 ≤ 267809527071^27*10000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6177770713 10000000000 267809527071 500000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (35/8 : ℝ)) 35 27 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1047235059/5000000000 : ℝ), (-2138697351/5000000000 : ℝ), (-6177770713/10000000000 : ℝ)] ![(13179864923441/100000000000000 : ℝ), (3325822965063/10000000000000 : ℝ), (267809527071/500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1047235059/5000000000 : ℝ)|^35 ≤ (13179864923441/100000000000000 : ℝ)^27
        have hw : |(-1047235059/5000000000 : ℝ)|=(1047235059/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2138697351/5000000000 : ℝ)|^35 ≤ (3325822965063/10000000000000 : ℝ)^27
        have hw : |(-2138697351/5000000000 : ℝ)|=(2138697351/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-6177770713/10000000000 : ℝ)|^35 ≤ (267809527071/500000000000 : ℝ)^27
        have hw : |(-6177770713/10000000000 : ℝ)|=(6177770713/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c309070_s0_1 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ)) (x : Fin 3 → ℝ) :
    (772221321/1250000000 : ℝ)*x 0 + (1069348693/2500000000 : ℝ)*x 1 + (-2094470231/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (772221321/1250000000 : ℝ)^35 ≤ (26780951892271/50000000000000 : ℝ)^27 := by
    have hnat : (772221321 : ℕ)^35*50000000000000^27 ≤ 26780951892271^27*1250000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      772221321 1250000000 26780951892271 50000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1069348693/2500000000 : ℝ)^35 ≤ (33258230356171/100000000000000 : ℝ)^27 := by
    have hnat : (1069348693 : ℕ)^35*100000000000000^27 ≤ 33258230356171^27*2500000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1069348693 2500000000 33258230356171 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2094470231/10000000000 : ℝ)^35 ≤ (2635973169041/20000000000000 : ℝ)^27 := by
    have hnat : (2094470231 : ℕ)^35*20000000000000^27 ≤ 2635973169041^27*10000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2094470231 10000000000 2635973169041 20000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (35/8 : ℝ)) 35 27 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(772221321/1250000000 : ℝ), (1069348693/2500000000 : ℝ), (-2094470231/10000000000 : ℝ)] ![(26780951892271/50000000000000 : ℝ), (33258230356171/100000000000000 : ℝ), (2635973169041/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(772221321/1250000000 : ℝ)|^35 ≤ (26780951892271/50000000000000 : ℝ)^27
        have hw : |(772221321/1250000000 : ℝ)|=(772221321/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1069348693/2500000000 : ℝ)|^35 ≤ (33258230356171/100000000000000 : ℝ)^27
        have hw : |(1069348693/2500000000 : ℝ)|=(1069348693/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2094470231/10000000000 : ℝ)|^35 ≤ (2635973169041/20000000000000 : ℝ)^27
        have hw : |(-2094470231/10000000000 : ℝ)|=(2094470231/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c309070_s0_6 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ)) (x : Fin 3 → ℝ) :
    (2598176821/5000000000 : ℝ)*x 0 + (-560526871/2500000000 : ℝ)*x 1 + (-5196353849/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2598176821/5000000000 : ℝ)^35 ≤ (8560345098391/20000000000000 : ℝ)^27 := by
    have hnat : (2598176821 : ℕ)^35*20000000000000^27 ≤ 8560345098391^27*5000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2598176821 5000000000 8560345098391 20000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (560526871/2500000000 : ℝ)^35 ≤ (14396546788007/100000000000000 : ℝ)^27 := by
    have hnat : (560526871 : ℕ)^35*100000000000000^27 ≤ 14396546788007^27*2500000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      560526871 2500000000 14396546788007 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5196353849/10000000000 : ℝ)^35 ≤ (42801727702183/100000000000000 : ℝ)^27 := by
    have hnat : (5196353849 : ℕ)^35*100000000000000^27 ≤ 42801727702183^27*10000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5196353849 10000000000 42801727702183 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (35/8 : ℝ)) 35 27 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2598176821/5000000000 : ℝ), (-560526871/2500000000 : ℝ), (-5196353849/10000000000 : ℝ)] ![(8560345098391/20000000000000 : ℝ), (14396546788007/100000000000000 : ℝ), (42801727702183/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2598176821/5000000000 : ℝ)|^35 ≤ (8560345098391/20000000000000 : ℝ)^27
        have hw : |(2598176821/5000000000 : ℝ)|=(2598176821/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-560526871/2500000000 : ℝ)|^35 ≤ (14396546788007/100000000000000 : ℝ)^27
        have hw : |(-560526871/2500000000 : ℝ)|=(560526871/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-5196353849/10000000000 : ℝ)|^35 ≤ (42801727702183/100000000000000 : ℝ)^27
        have hw : |(-5196353849/10000000000 : ℝ)|=(5196353849/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c309070_s0_7 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ)) (x : Fin 3 → ℝ) :
    (-195608201/1000000000 : ℝ)*x 0 + (-281799809/625000000 : ℝ)*x 1 + (-758469671/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (195608201/1000000000 : ℝ)^35 ≤ (12062231769487/100000000000000 : ℝ)^27 := by
    have hnat : (195608201 : ℕ)^35*100000000000000^27 ≤ 12062231769487^27*1000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      195608201 1000000000 12062231769487 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (281799809/625000000 : ℝ)^35 ≤ (2225564341239/6250000000000 : ℝ)^27 := by
    have hnat : (281799809 : ℕ)^35*6250000000000^27 ≤ 2225564341239^27*625000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      281799809 625000000 2225564341239 6250000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (758469671/1250000000 : ℝ)^35 ≤ (654109234521/1250000000000 : ℝ)^27 := by
    have hnat : (758469671 : ℕ)^35*1250000000000^27 ≤ 654109234521^27*1250000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      758469671 1250000000 654109234521 1250000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (35/8 : ℝ)) 35 27 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-195608201/1000000000 : ℝ), (-281799809/625000000 : ℝ), (-758469671/1250000000 : ℝ)] ![(12062231769487/100000000000000 : ℝ), (2225564341239/6250000000000 : ℝ), (654109234521/1250000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-195608201/1000000000 : ℝ)|^35 ≤ (12062231769487/100000000000000 : ℝ)^27
        have hw : |(-195608201/1000000000 : ℝ)|=(195608201/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-281799809/625000000 : ℝ)|^35 ≤ (2225564341239/6250000000000 : ℝ)^27
        have hw : |(-281799809/625000000 : ℝ)|=(281799809/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-758469671/1250000000 : ℝ)|^35 ≤ (654109234521/1250000000000 : ℝ)^27
        have hw : |(-758469671/1250000000 : ℝ)|=(758469671/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c309070_s0_8 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ)) (x : Fin 3 → ℝ) :
    (153165837/250000000 : ℝ)*x 0 + (4509001653/10000000000 : ℝ)*x 1 + (-374566309/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (153165837/250000000 : ℝ)^35 ≤ (52987879114399/100000000000000 : ℝ)^27 := by
    have hnat : (153165837 : ℕ)^35*100000000000000^27 ≤ 52987879114399^27*250000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      153165837 250000000 52987879114399 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4509001653/10000000000 : ℝ)^35 ≤ (35611125229721/100000000000000 : ℝ)^27 := by
    have hnat : (4509001653 : ℕ)^35*100000000000000^27 ≤ 35611125229721^27*10000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4509001653 10000000000 35611125229721 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (374566309/2000000000 : ℝ)^35 ≤ (11400995643323/100000000000000 : ℝ)^27 := by
    have hnat : (374566309 : ℕ)^35*100000000000000^27 ≤ 11400995643323^27*2000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      374566309 2000000000 11400995643323 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (35/8 : ℝ)) 35 27 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(153165837/250000000 : ℝ), (4509001653/10000000000 : ℝ), (-374566309/2000000000 : ℝ)] ![(52987879114399/100000000000000 : ℝ), (35611125229721/100000000000000 : ℝ), (11400995643323/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(153165837/250000000 : ℝ)|^35 ≤ (52987879114399/100000000000000 : ℝ)^27
        have hw : |(153165837/250000000 : ℝ)|=(153165837/250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4509001653/10000000000 : ℝ)|^35 ≤ (35611125229721/100000000000000 : ℝ)^27
        have hw : |(4509001653/10000000000 : ℝ)|=(4509001653/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-374566309/2000000000 : ℝ)|^35 ≤ (11400995643323/100000000000000 : ℝ)^27
        have hw : |(-374566309/2000000000 : ℝ)|=(374566309/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c309070_s0_9 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ)) (x : Fin 3 → ℝ) :
    (4011980511/10000000000 : ℝ)*x 0 + (-14653201/31250000 : ℝ)*x 1 + (165788061/400000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4011980511/10000000000 : ℝ)^35 ≤ (15304019304833/50000000000000 : ℝ)^27 := by
    have hnat : (4011980511 : ℕ)^35*50000000000000^27 ≤ 15304019304833^27*10000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4011980511 10000000000 15304019304833 50000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (14653201/31250000 : ℝ)^35 ≤ (1498598988633/4000000000000 : ℝ)^27 := by
    have hnat : (14653201 : ℕ)^35*4000000000000^27 ≤ 1498598988633^27*31250000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      14653201 31250000 1498598988633 4000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (165788061/400000000 : ℝ)^35 ≤ (3990873332401/12500000000000 : ℝ)^27 := by
    have hnat : (165788061 : ℕ)^35*12500000000000^27 ≤ 3990873332401^27*400000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      165788061 400000000 3990873332401 12500000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (35/8 : ℝ)) 35 27 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4011980511/10000000000 : ℝ), (-14653201/31250000 : ℝ), (165788061/400000000 : ℝ)] ![(15304019304833/50000000000000 : ℝ), (1498598988633/4000000000000 : ℝ), (3990873332401/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4011980511/10000000000 : ℝ)|^35 ≤ (15304019304833/50000000000000 : ℝ)^27
        have hw : |(4011980511/10000000000 : ℝ)|=(4011980511/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-14653201/31250000 : ℝ)|^35 ≤ (1498598988633/4000000000000 : ℝ)^27
        have hw : |(-14653201/31250000 : ℝ)|=(14653201/31250000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(165788061/400000000 : ℝ)|^35 ≤ (3990873332401/12500000000000 : ℝ)^27
        have hw : |(165788061/400000000 : ℝ)|=(165788061/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c309070_s0_13 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ)) (x : Fin 3 → ℝ) :
    (1041407021/2000000000 : ℝ)*x 0 + (-47520339/250000000 : ℝ)*x 1 + (-1360941677/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1041407021/2000000000 : ℝ)^35 ≤ (42915810813201/100000000000000 : ℝ)^27 := by
    have hnat : (1041407021 : ℕ)^35*100000000000000^27 ≤ 42915810813201^27*2000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1041407021 2000000000 42915810813201 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (47520339/250000000 : ℝ)^35 ≤ (2905574269643/25000000000000 : ℝ)^27 := by
    have hnat : (47520339 : ℕ)^35*25000000000000^27 ≤ 2905574269643^27*250000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      47520339 250000000 2905574269643 25000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1360941677/2500000000 : ℝ)^35 ≤ (9092378419673/20000000000000 : ℝ)^27 := by
    have hnat : (1360941677 : ℕ)^35*20000000000000^27 ≤ 9092378419673^27*2500000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1360941677 2500000000 9092378419673 20000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (35/8 : ℝ)) 35 27 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1041407021/2000000000 : ℝ), (-47520339/250000000 : ℝ), (-1360941677/2500000000 : ℝ)] ![(42915810813201/100000000000000 : ℝ), (2905574269643/25000000000000 : ℝ), (9092378419673/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1041407021/2000000000 : ℝ)|^35 ≤ (42915810813201/100000000000000 : ℝ)^27
        have hw : |(1041407021/2000000000 : ℝ)|=(1041407021/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-47520339/250000000 : ℝ)|^35 ≤ (2905574269643/25000000000000 : ℝ)^27
        have hw : |(-47520339/250000000 : ℝ)|=(47520339/250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1360941677/2500000000 : ℝ)|^35 ≤ (9092378419673/20000000000000 : ℝ)^27
        have hw : |(-1360941677/2500000000 : ℝ)|=(1360941677/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c309070_s0_14 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ)) (x : Fin 3 → ℝ) :
    (-1896345563/10000000000 : ℝ)*x 0 + (-4072947513/10000000000 : ℝ)*x 1 + (-1299818979/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1896345563/10000000000 : ℝ)^35 ≤ (1158689585617/10000000000000 : ℝ)^27 := by
    have hnat : (1896345563 : ℕ)^35*10000000000000^27 ≤ 1158689585617^27*10000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1896345563 10000000000 1158689585617 10000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4072947513/10000000000 : ℝ)^35 ≤ (1560616678769/5000000000000 : ℝ)^27 := by
    have hnat : (4072947513 : ℕ)^35*5000000000000^27 ≤ 1560616678769^27*10000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4072947513 10000000000 1560616678769 5000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1299818979/2000000000 : ℝ)^35 ≤ (28600385276763/50000000000000 : ℝ)^27 := by
    have hnat : (1299818979 : ℕ)^35*50000000000000^27 ≤ 28600385276763^27*2000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1299818979 2000000000 28600385276763 50000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (35/8 : ℝ)) 35 27 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1896345563/10000000000 : ℝ), (-4072947513/10000000000 : ℝ), (-1299818979/2000000000 : ℝ)] ![(1158689585617/10000000000000 : ℝ), (1560616678769/5000000000000 : ℝ), (28600385276763/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1896345563/10000000000 : ℝ)|^35 ≤ (1158689585617/10000000000000 : ℝ)^27
        have hw : |(-1896345563/10000000000 : ℝ)|=(1896345563/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-4072947513/10000000000 : ℝ)|^35 ≤ (1560616678769/5000000000000 : ℝ)^27
        have hw : |(-4072947513/10000000000 : ℝ)|=(4072947513/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1299818979/2000000000 : ℝ)|^35 ≤ (28600385276763/50000000000000 : ℝ)^27
        have hw : |(-1299818979/2000000000 : ℝ)|=(1299818979/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c309070_s0_15 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ)) (x : Fin 3 → ℝ) :
    (3134665151/5000000000 : ℝ)*x 0 + (877019681/2000000000 : ℝ)*x 1 + (-457335217/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (3134665151/5000000000 : ℝ)^35 ≤ (54593197262667/100000000000000 : ℝ)^27 := by
    have hnat : (3134665151 : ℕ)^35*100000000000000^27 ≤ 54593197262667^27*5000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3134665151 5000000000 54593197262667 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (877019681/2000000000 : ℝ)^35 ≤ (8586954425649/25000000000000 : ℝ)^27 := by
    have hnat : (877019681 : ℕ)^35*25000000000000^27 ≤ 8586954425649^27*2000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      877019681 2000000000 8586954425649 25000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (457335217/2500000000 : ℝ)^35 ≤ (11058985021897/100000000000000 : ℝ)^27 := by
    have hnat : (457335217 : ℕ)^35*100000000000000^27 ≤ 11058985021897^27*2500000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      457335217 2500000000 11058985021897 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (35/8 : ℝ)) 35 27 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(3134665151/5000000000 : ℝ), (877019681/2000000000 : ℝ), (-457335217/2500000000 : ℝ)] ![(54593197262667/100000000000000 : ℝ), (8586954425649/25000000000000 : ℝ), (11058985021897/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(3134665151/5000000000 : ℝ)|^35 ≤ (54593197262667/100000000000000 : ℝ)^27
        have hw : |(3134665151/5000000000 : ℝ)|=(3134665151/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(877019681/2000000000 : ℝ)|^35 ≤ (8586954425649/25000000000000 : ℝ)^27
        have hw : |(877019681/2000000000 : ℝ)|=(877019681/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-457335217/2500000000 : ℝ)|^35 ≤ (11058985021897/100000000000000 : ℝ)^27
        have hw : |(-457335217/2500000000 : ℝ)|=(457335217/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c309070_s0_16 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ)) (x : Fin 3 → ℝ) :
    (64393573/156250000 : ℝ)*x 0 + (-1001958417/2000000000 : ℝ)*x 1 + (3692573291/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (64393573/156250000 : ℝ)^35 ≤ (31692397122137/100000000000000 : ℝ)^27 := by
    have hnat : (64393573 : ℕ)^35*100000000000000^27 ≤ 31692397122137^27*156250000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      64393573 156250000 31692397122137 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1001958417/2000000000 : ℝ)^35 ≤ (10205103190393/25000000000000 : ℝ)^27 := by
    have hnat : (1001958417 : ℕ)^35*25000000000000^27 ≤ 10205103190393^27*2000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1001958417 2000000000 10205103190393 25000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3692573291/10000000000 : ℝ)^35 ≤ (549743801959/2000000000000 : ℝ)^27 := by
    have hnat : (3692573291 : ℕ)^35*2000000000000^27 ≤ 549743801959^27*10000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3692573291 10000000000 549743801959 2000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (35/8 : ℝ)) 35 27 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(64393573/156250000 : ℝ), (-1001958417/2000000000 : ℝ), (3692573291/10000000000 : ℝ)] ![(31692397122137/100000000000000 : ℝ), (10205103190393/25000000000000 : ℝ), (549743801959/2000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(64393573/156250000 : ℝ)|^35 ≤ (31692397122137/100000000000000 : ℝ)^27
        have hw : |(64393573/156250000 : ℝ)|=(64393573/156250000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1001958417/2000000000 : ℝ)|^35 ≤ (10205103190393/25000000000000 : ℝ)^27
        have hw : |(-1001958417/2000000000 : ℝ)|=(1001958417/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(3692573291/10000000000 : ℝ)|^35 ≤ (549743801959/2000000000000 : ℝ)^27
        have hw : |(3692573291/10000000000 : ℝ)|=(3692573291/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c309070_s0_20 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ)) (x : Fin 3 → ℝ) :
    (156354393/312500000 : ℝ)*x 0 + (-495181189/2500000000 : ℝ)*x 1 + (-223368699/400000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (156354393/312500000 : ℝ)^35 ≤ (40752282447873/100000000000000 : ℝ)^27 := by
    have hnat : (156354393 : ℕ)^35*100000000000000^27 ≤ 40752282447873^27*312500000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      156354393 312500000 40752282447873 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (495181189/2500000000 : ℝ)^35 ≤ (12259583715217/100000000000000 : ℝ)^27 := by
    have hnat : (495181189 : ℕ)^35*100000000000000^27 ≤ 12259583715217^27*2500000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      495181189 2500000000 12259583715217 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (223368699/400000000 : ℝ)^35 ≤ (46988133821739/100000000000000 : ℝ)^27 := by
    have hnat : (223368699 : ℕ)^35*100000000000000^27 ≤ 46988133821739^27*400000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      223368699 400000000 46988133821739 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (35/8 : ℝ)) 35 27 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(156354393/312500000 : ℝ), (-495181189/2500000000 : ℝ), (-223368699/400000000 : ℝ)] ![(40752282447873/100000000000000 : ℝ), (12259583715217/100000000000000 : ℝ), (46988133821739/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(156354393/312500000 : ℝ)|^35 ≤ (40752282447873/100000000000000 : ℝ)^27
        have hw : |(156354393/312500000 : ℝ)|=(156354393/312500000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-495181189/2500000000 : ℝ)|^35 ≤ (12259583715217/100000000000000 : ℝ)^27
        have hw : |(-495181189/2500000000 : ℝ)|=(495181189/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-223368699/400000000 : ℝ)|^35 ≤ (46988133821739/100000000000000 : ℝ)^27
        have hw : |(-223368699/400000000 : ℝ)|=(223368699/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c309070_s0_21 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ)) (x : Fin 3 → ℝ) :
    (-73637641/400000000 : ℝ)*x 0 + (-445343127/1000000000 : ℝ)*x 1 + (-6199547223/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (73637641/400000000 : ℝ)^35 ≤ (69687346911/625000000000 : ℝ)^27 := by
    have hnat : (73637641 : ℕ)^35*625000000000^27 ≤ 69687346911^27*400000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      73637641 400000000 69687346911 625000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (445343127/1000000000 : ℝ)^35 ≤ (4380405585173/12500000000000 : ℝ)^27 := by
    have hnat : (445343127 : ℕ)^35*12500000000000^27 ≤ 4380405585173^27*1000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      445343127 1000000000 4380405585173 12500000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (6199547223/10000000000 : ℝ)^35 ≤ (13451694947573/25000000000000 : ℝ)^27 := by
    have hnat : (6199547223 : ℕ)^35*25000000000000^27 ≤ 13451694947573^27*10000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6199547223 10000000000 13451694947573 25000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (35/8 : ℝ)) 35 27 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-73637641/400000000 : ℝ), (-445343127/1000000000 : ℝ), (-6199547223/10000000000 : ℝ)] ![(69687346911/625000000000 : ℝ), (4380405585173/12500000000000 : ℝ), (13451694947573/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-73637641/400000000 : ℝ)|^35 ≤ (69687346911/625000000000 : ℝ)^27
        have hw : |(-73637641/400000000 : ℝ)|=(73637641/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-445343127/1000000000 : ℝ)|^35 ≤ (4380405585173/12500000000000 : ℝ)^27
        have hw : |(-445343127/1000000000 : ℝ)|=(445343127/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-6199547223/10000000000 : ℝ)|^35 ≤ (13451694947573/25000000000000 : ℝ)^27
        have hw : |(-6199547223/10000000000 : ℝ)|=(6199547223/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c309070_s0_22 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ)) (x : Fin 3 → ℝ) :
    (3244832589/5000000000 : ℝ)*x 0 + (102645511/250000000 : ℝ)*x 1 + (-1868586783/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (3244832589/5000000000 : ℝ)^35 ≤ (7136651079191/12500000000000 : ℝ)^27 := by
    have hnat : (3244832589 : ℕ)^35*12500000000000^27 ≤ 7136651079191^27*5000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3244832589 5000000000 7136651079191 12500000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (102645511/250000000 : ℝ)^35 ≤ (985602535069/3125000000000 : ℝ)^27 := by
    have hnat : (102645511 : ℕ)^35*3125000000000^27 ≤ 985602535069^27*250000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      102645511 250000000 985602535069 3125000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1868586783/10000000000 : ℝ)^35 ≤ (11367510222541/100000000000000 : ℝ)^27 := by
    have hnat : (1868586783 : ℕ)^35*100000000000000^27 ≤ 11367510222541^27*10000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1868586783 10000000000 11367510222541 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (35/8 : ℝ)) 35 27 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(3244832589/5000000000 : ℝ), (102645511/250000000 : ℝ), (-1868586783/10000000000 : ℝ)] ![(7136651079191/12500000000000 : ℝ), (985602535069/3125000000000 : ℝ), (11367510222541/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(3244832589/5000000000 : ℝ)|^35 ≤ (7136651079191/12500000000000 : ℝ)^27
        have hw : |(3244832589/5000000000 : ℝ)|=(3244832589/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(102645511/250000000 : ℝ)|^35 ≤ (985602535069/3125000000000 : ℝ)^27
        have hw : |(102645511/250000000 : ℝ)|=(102645511/250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1868586783/10000000000 : ℝ)|^35 ≤ (11367510222541/100000000000000 : ℝ)^27
        have hw : |(-1868586783/10000000000 : ℝ)|=(1868586783/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c309070_s0_23 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ)) (x : Fin 3 → ℝ) :
    (459864449/1250000000 : ℝ)*x 0 + (-1272201029/2500000000 : ℝ)*x 1 + (202515387/500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (459864449/1250000000 : ℝ)^35 ≤ (3419434024919/12500000000000 : ℝ)^27 := by
    have hnat : (459864449 : ℕ)^35*12500000000000^27 ≤ 3419434024919^27*1250000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      459864449 1250000000 3419434024919 12500000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1272201029/2500000000 : ℝ)^35 ≤ (41656910997759/100000000000000 : ℝ)^27 := by
    have hnat : (1272201029 : ℕ)^35*100000000000000^27 ≤ 41656910997759^27*2500000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1272201029 2500000000 41656910997759 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (202515387/500000000 : ℝ)^35 ≤ (7746904196513/25000000000000 : ℝ)^27 := by
    have hnat : (202515387 : ℕ)^35*25000000000000^27 ≤ 7746904196513^27*500000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      202515387 500000000 7746904196513 25000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (35/8 : ℝ)) 35 27 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(459864449/1250000000 : ℝ), (-1272201029/2500000000 : ℝ), (202515387/500000000 : ℝ)] ![(3419434024919/12500000000000 : ℝ), (41656910997759/100000000000000 : ℝ), (7746904196513/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(459864449/1250000000 : ℝ)|^35 ≤ (3419434024919/12500000000000 : ℝ)^27
        have hw : |(459864449/1250000000 : ℝ)|=(459864449/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1272201029/2500000000 : ℝ)|^35 ≤ (41656910997759/100000000000000 : ℝ)^27
        have hw : |(-1272201029/2500000000 : ℝ)|=(1272201029/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(202515387/500000000 : ℝ)|^35 ≤ (7746904196513/25000000000000 : ℝ)^27
        have hw : |(202515387/500000000 : ℝ)|=(202515387/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c309070_s0_27 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ)) (x : Fin 3 → ℝ) :
    (2804657949/5000000000 : ℝ)*x 0 + (-2029217469/10000000000 : ℝ)*x 1 + (-988058763/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2804657949/5000000000 : ℝ)^35 ≤ (23631040037667/50000000000000 : ℝ)^27 := by
    have hnat : (2804657949 : ℕ)^35*50000000000000^27 ≤ 23631040037667^27*5000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2804657949 5000000000 23631040037667 50000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2029217469/10000000000 : ℝ)^35 ≤ (3162515250217/25000000000000 : ℝ)^27 := by
    have hnat : (2029217469 : ℕ)^35*25000000000000^27 ≤ 3162515250217^27*10000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2029217469 10000000000 3162515250217 25000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (988058763/2000000000 : ℝ)^35 ≤ (2004392944929/5000000000000 : ℝ)^27 := by
    have hnat : (988058763 : ℕ)^35*5000000000000^27 ≤ 2004392944929^27*2000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      988058763 2000000000 2004392944929 5000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (35/8 : ℝ)) 35 27 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2804657949/5000000000 : ℝ), (-2029217469/10000000000 : ℝ), (-988058763/2000000000 : ℝ)] ![(23631040037667/50000000000000 : ℝ), (3162515250217/25000000000000 : ℝ), (2004392944929/5000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2804657949/5000000000 : ℝ)|^35 ≤ (23631040037667/50000000000000 : ℝ)^27
        have hw : |(2804657949/5000000000 : ℝ)|=(2804657949/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2029217469/10000000000 : ℝ)|^35 ≤ (3162515250217/25000000000000 : ℝ)^27
        have hw : |(-2029217469/10000000000 : ℝ)|=(2029217469/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-988058763/2000000000 : ℝ)|^35 ≤ (2004392944929/5000000000000 : ℝ)^27
        have hw : |(-988058763/2000000000 : ℝ)|=(988058763/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c309070_s1_0 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ)) (x : Fin 3 → ℝ) :
    (-3397246273/10000000000 : ℝ)*x 0 + (-413056811/1000000000 : ℝ)*x 1 + (-5265568977/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (3397246273/10000000000 : ℝ)^35 ≤ (24671849472927/100000000000000 : ℝ)^27 := by
    have hnat : (3397246273 : ℕ)^35*100000000000000^27 ≤ 24671849472927^27*10000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3397246273 10000000000 24671849472927 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (413056811/1000000000 : ℝ)^35 ≤ (7946482269597/25000000000000 : ℝ)^27 := by
    have hnat : (413056811 : ℕ)^35*25000000000000^27 ≤ 7946482269597^27*1000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      413056811 1000000000 7946482269597 25000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5265568977/10000000000 : ℝ)^35 ≤ (1088555536061/2500000000000 : ℝ)^27 := by
    have hnat : (5265568977 : ℕ)^35*2500000000000^27 ≤ 1088555536061^27*10000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5265568977 10000000000 1088555536061 2500000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (35/8 : ℝ)) 35 27 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-3397246273/10000000000 : ℝ), (-413056811/1000000000 : ℝ), (-5265568977/10000000000 : ℝ)] ![(24671849472927/100000000000000 : ℝ), (7946482269597/25000000000000 : ℝ), (1088555536061/2500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-3397246273/10000000000 : ℝ)|^35 ≤ (24671849472927/100000000000000 : ℝ)^27
        have hw : |(-3397246273/10000000000 : ℝ)|=(3397246273/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-413056811/1000000000 : ℝ)|^35 ≤ (7946482269597/25000000000000 : ℝ)^27
        have hw : |(-413056811/1000000000 : ℝ)|=(413056811/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-5265568977/10000000000 : ℝ)|^35 ≤ (1088555536061/2500000000000 : ℝ)^27
        have hw : |(-5265568977/10000000000 : ℝ)|=(5265568977/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c309070_s1_1 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ)) (x : Fin 3 → ℝ) :
    (5265181077/10000000000 : ℝ)*x 0 + (165244757/400000000 : ℝ)*x 1 + (-3397104283/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5265181077/10000000000 : ℝ)^35 ≤ (43538063441379/100000000000000 : ℝ)^27 := by
    have hnat : (5265181077 : ℕ)^35*100000000000000^27 ≤ 43538063441379^27*10000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5265181077 10000000000 43538063441379 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (165244757/400000000 : ℝ)^35 ≤ (6358284755057/20000000000000 : ℝ)^27 := by
    have hnat : (165244757 : ℕ)^35*20000000000000^27 ≤ 6358284755057^27*400000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      165244757 400000000 6358284755057 20000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3397104283/10000000000 : ℝ)^35 ≤ (24670512772687/100000000000000 : ℝ)^27 := by
    have hnat : (3397104283 : ℕ)^35*100000000000000^27 ≤ 24670512772687^27*10000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3397104283 10000000000 24670512772687 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (35/8 : ℝ)) 35 27 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5265181077/10000000000 : ℝ), (165244757/400000000 : ℝ), (-3397104283/10000000000 : ℝ)] ![(43538063441379/100000000000000 : ℝ), (6358284755057/20000000000000 : ℝ), (24670512772687/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5265181077/10000000000 : ℝ)|^35 ≤ (43538063441379/100000000000000 : ℝ)^27
        have hw : |(5265181077/10000000000 : ℝ)|=(5265181077/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(165244757/400000000 : ℝ)|^35 ≤ (6358284755057/20000000000000 : ℝ)^27
        have hw : |(165244757/400000000 : ℝ)|=(165244757/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-3397104283/10000000000 : ℝ)|^35 ≤ (24670512772687/100000000000000 : ℝ)^27
        have hw : |(-3397104283/10000000000 : ℝ)|=(3397104283/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c309070_s1_2 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ)) (x : Fin 3 → ℝ) :
    (1996097287/5000000000 : ℝ)*x 0 + (-2426970297/5000000000 : ℝ)*x 1 + (498936931/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1996097287/5000000000 : ℝ)^35 ≤ (7603126432329/25000000000000 : ℝ)^27 := by
    have hnat : (1996097287 : ℕ)^35*25000000000000^27 ≤ 7603126432329^27*5000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1996097287 5000000000 7603126432329 25000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2426970297/5000000000 : ℝ)^35 ≤ (19590946170629/50000000000000 : ℝ)^27 := by
    have hnat : (2426970297 : ℕ)^35*50000000000000^27 ≤ 19590946170629^27*5000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2426970297 5000000000 19590946170629 50000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (498936931/1250000000 : ℝ)^35 ≤ (3040560191711/10000000000000 : ℝ)^27 := by
    have hnat : (498936931 : ℕ)^35*10000000000000^27 ≤ 3040560191711^27*1250000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      498936931 1250000000 3040560191711 10000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (35/8 : ℝ)) 35 27 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1996097287/5000000000 : ℝ), (-2426970297/5000000000 : ℝ), (498936931/1250000000 : ℝ)] ![(7603126432329/25000000000000 : ℝ), (19590946170629/50000000000000 : ℝ), (3040560191711/10000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1996097287/5000000000 : ℝ)|^35 ≤ (7603126432329/25000000000000 : ℝ)^27
        have hw : |(1996097287/5000000000 : ℝ)|=(1996097287/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2426970297/5000000000 : ℝ)|^35 ≤ (19590946170629/50000000000000 : ℝ)^27
        have hw : |(-2426970297/5000000000 : ℝ)|=(2426970297/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(498936931/1250000000 : ℝ)|^35 ≤ (3040560191711/10000000000000 : ℝ)^27
        have hw : |(498936931/1250000000 : ℝ)|=(498936931/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c309070_s1_6 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ)) (x : Fin 3 → ℝ) :
    (230379801/500000000 : ℝ)*x 0 + (-3615170463/10000000000 : ℝ)*x 1 + (-2304274973/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (230379801/500000000 : ℝ)^35 ≤ (7324754944479/20000000000000 : ℝ)^27 := by
    have hnat : (230379801 : ℕ)^35*20000000000000^27 ≤ 7324754944479^27*500000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      230379801 500000000 7324754944479 20000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3615170463/10000000000 : ℝ)^35 ≤ (13371310641971/50000000000000 : ℝ)^27 := by
    have hnat : (3615170463 : ℕ)^35*50000000000000^27 ≤ 13371310641971^27*10000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3615170463 10000000000 13371310641971 50000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2304274973/5000000000 : ℝ)^35 ≤ (7326720797259/20000000000000 : ℝ)^27 := by
    have hnat : (2304274973 : ℕ)^35*20000000000000^27 ≤ 7326720797259^27*5000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2304274973 5000000000 7326720797259 20000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (35/8 : ℝ)) 35 27 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(230379801/500000000 : ℝ), (-3615170463/10000000000 : ℝ), (-2304274973/5000000000 : ℝ)] ![(7324754944479/20000000000000 : ℝ), (13371310641971/50000000000000 : ℝ), (7326720797259/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(230379801/500000000 : ℝ)|^35 ≤ (7324754944479/20000000000000 : ℝ)^27
        have hw : |(230379801/500000000 : ℝ)|=(230379801/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-3615170463/10000000000 : ℝ)|^35 ≤ (13371310641971/50000000000000 : ℝ)^27
        have hw : |(-3615170463/10000000000 : ℝ)|=(3615170463/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2304274973/5000000000 : ℝ)|^35 ≤ (7326720797259/20000000000000 : ℝ)^27
        have hw : |(-2304274973/5000000000 : ℝ)|=(2304274973/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_c309070 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (159247/100000 : ℝ) (91323/50000 : ℝ) (77509/100000 : ℝ) X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, false, false], ![true, true, false]]) : False := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : RawLinearData _ _ X N P T := raw_linear_data (by linarith : (1 : ℝ) ≤ p) X hX.raw
  have bounds := raw_linear_data_bounds f (by norm_num)
  have main0 : (77509/100000 : ℝ)*P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.main 0
    change (77509/100000 : ℝ)*P 0 ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order0 : 0 ≤ ((1 : ℝ)*(X 1 2+X 2 2)) ∧ ((1 : ℝ)*(X 1 2+X 2 2)) ≤ ((1 : ℝ)*(X 1 1+X 2 1)) ∧ ((1 : ℝ)*(X 1 1+X 2 1)) ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.ordered 0
    change 0 ≤ ((1 : ℝ)*pair X 0 2) ∧ ((1 : ℝ)*pair X 0 2) ≤ ((1 : ℝ)*pair X 0 1) ∧ ((1 : ℝ)*pair X 0 1) ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main1 : (77509/100000 : ℝ)*P 1 ≤ ((-1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.main 1
    change (77509/100000 : ℝ)*P 1 ≤ ((-1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order1 : 0 ≤ ((-1 : ℝ)*(X 0 0+X 2 0)) ∧ ((-1 : ℝ)*(X 0 0+X 2 0)) ≤ ((-1 : ℝ)*(X 0 2+X 2 2)) ∧ ((-1 : ℝ)*(X 0 2+X 2 2)) ≤ ((-1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.ordered 1
    change 0 ≤ ((-1 : ℝ)*pair X 1 0) ∧ ((-1 : ℝ)*pair X 1 0) ≤ ((-1 : ℝ)*pair X 1 2) ∧ ((-1 : ℝ)*pair X 1 2) ≤ ((-1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main2 : (77509/100000 : ℝ)*P 2 ≤ ((-1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.main 2
    change (77509/100000 : ℝ)*P 2 ≤ ((-1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order2 : 0 ≤ ((1 : ℝ)*(X 0 1+X 1 1)) ∧ ((1 : ℝ)*(X 0 1+X 1 1)) ≤ ((1 : ℝ)*(X 0 0+X 1 0)) ∧ ((1 : ℝ)*(X 0 0+X 1 0)) ≤ ((-1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.ordered 2
    change 0 ≤ ((1 : ℝ)*pair X 2 1) ∧ ((1 : ℝ)*pair X 2 1) ≤ ((1 : ℝ)*pair X 2 0) ∧ ((1 : ℝ)*pair X 2 0) ≤ ((-1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have base1 : ((1 : ℝ)*N 0+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 0]
  have base22 : ((-1 : ℝ)*X 2 1+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    linarith only [(f.coord 2 1).1]
  have base25 : ((1 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    linarith only [(f.coord 2 2).2]
  have base39 : ((-1 : ℝ)*X 1 2+(-1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order0.1]
  have base40 : ((-1 : ℝ)*X 1 1+(1 : ℝ)*X 1 2+(-1 : ℝ)*X 2 1+(1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order0.2.1]
  have base49 : ((1 : ℝ)*X 0 0+(1 : ℝ)*X 2 0) ≤ (0 : ℝ) := by
    linarith only [order1.1]
  have base54 : ((-1 : ℝ)*N 2+(1 : ℝ)*P 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    linarith only [f.Ptotal 2]
  have base59 : ((-1 : ℝ)*X 0 1+(-1 : ℝ)*X 1 1) ≤ (0 : ℝ) := by
    linarith only [order2.1]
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
  have s0_pow0 : (1 : ℝ) ^ (69/16 : ℝ) ≤ (1 : ℝ) := by
    have hpowers : (1 : ℝ)^69 ≤ (1 : ℝ)^16 := by
      have hnat : (1 : ℕ)^69*1^16 ≤ 1^16*1^69 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        1 1 1 1 69 16 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (1 : ℝ)) (X := (1 : ℝ)) (by norm_num) (by norm_num) 69 16 (by norm_num) hpowers
    exact h
  have s0_corner0a : (2 : ℝ) ≤ (5871837947492399/5000000000000000 : ℝ) ^ (69/16 : ℝ) := by
    have hpowers : (2 : ℝ)^16 ≤ (5871837947492399/5000000000000000 : ℝ)^69 := by
      have hnat : (2 : ℕ)^16*5000000000000000^69 ≤ 5871837947492399^69*1^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2 1 5871837947492399 5000000000000000 16 69 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5871837947492399/5000000000000000 : ℝ)) (X := (2 : ℝ)) (by norm_num) 69 16 (by norm_num) hpowers
    exact h
  have s0_corner0b : (3 : ℝ) ≤ (12901399174522839/10000000000000000 : ℝ) ^ (69/16 : ℝ) := by
    have hpowers : (3 : ℝ)^16 ≤ (12901399174522839/10000000000000000 : ℝ)^69 := by
      have hnat : (3 : ℕ)^16*10000000000000000^69 ≤ 12901399174522839^69*1^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        3 1 12901399174522839 10000000000000000 16 69 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (12901399174522839/10000000000000000 : ℝ)) (X := (3 : ℝ)) (by norm_num) 69 16 (by norm_num) hpowers
    exact h
  have major_s0_0 : P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0))+(871837947492399/5000000000000000 : ℝ)*((1 : ℝ)*(X 1 1+X 2 1))+(1157723279538041/10000000000000000 : ℝ)*((1 : ℝ)*(X 1 2+X 2 2)) := by
    have hh := chart_majorant (a := (69/16 : ℝ)) (rho := (1 : ℝ)) (alpha := (871837947492399/5000000000000000 : ℝ)) (beta := (1157723279538041/10000000000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s0_pow0,s0_corner0a]) (by linarith only [s0_pow0,s0_corner0b])
      X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, false, false], ![true, true, false]] hX 0 (by
        change ((1 : ℝ)*pair X 0 1) ≤ (1 : ℝ)*((1 : ℝ)*pair X 0 0)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [order0.2.2])
    change lpNorm p (pair X 0) ≤ ((1 : ℝ)*pair X 0 0)+(871837947492399/5000000000000000 : ℝ)*((1 : ℝ)*pair X 0 1)+(1157723279538041/10000000000000000 : ℝ)*((1 : ℝ)*pair X 0 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s0_pow1 : (1 : ℝ) ^ (69/16 : ℝ) ≤ (1 : ℝ) := by
    have hpowers : (1 : ℝ)^69 ≤ (1 : ℝ)^16 := by
      have hnat : (1 : ℕ)^69*1^16 ≤ 1^16*1^69 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        1 1 1 1 69 16 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (1 : ℝ)) (X := (1 : ℝ)) (by norm_num) (by norm_num) 69 16 (by norm_num) hpowers
    exact h
  have s0_corner1a : (2 : ℝ) ≤ (5871837947492399/5000000000000000 : ℝ) ^ (69/16 : ℝ) := by
    have hpowers : (2 : ℝ)^16 ≤ (5871837947492399/5000000000000000 : ℝ)^69 := by
      have hnat : (2 : ℕ)^16*5000000000000000^69 ≤ 5871837947492399^69*1^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2 1 5871837947492399 5000000000000000 16 69 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5871837947492399/5000000000000000 : ℝ)) (X := (2 : ℝ)) (by norm_num) 69 16 (by norm_num) hpowers
    exact h
  have s0_corner1b : (3 : ℝ) ≤ (12901399174522839/10000000000000000 : ℝ) ^ (69/16 : ℝ) := by
    have hpowers : (3 : ℝ)^16 ≤ (12901399174522839/10000000000000000 : ℝ)^69 := by
      have hnat : (3 : ℕ)^16*10000000000000000^69 ≤ 12901399174522839^69*1^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        3 1 12901399174522839 10000000000000000 16 69 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (12901399174522839/10000000000000000 : ℝ)) (X := (3 : ℝ)) (by norm_num) 69 16 (by norm_num) hpowers
    exact h
  have major_s0_1 : P 1 ≤ ((-1 : ℝ)*(X 0 1+X 2 1))+(871837947492399/5000000000000000 : ℝ)*((-1 : ℝ)*(X 0 2+X 2 2))+(1157723279538041/10000000000000000 : ℝ)*((-1 : ℝ)*(X 0 0+X 2 0)) := by
    have hh := chart_majorant (a := (69/16 : ℝ)) (rho := (1 : ℝ)) (alpha := (871837947492399/5000000000000000 : ℝ)) (beta := (1157723279538041/10000000000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s0_pow1,s0_corner1a]) (by linarith only [s0_pow1,s0_corner1b])
      X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, false, false], ![true, true, false]] hX 1 (by
        change ((-1 : ℝ)*pair X 1 2) ≤ (1 : ℝ)*((-1 : ℝ)*pair X 1 1)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [order1.2.2])
    change lpNorm p (pair X 1) ≤ ((-1 : ℝ)*pair X 1 1)+(871837947492399/5000000000000000 : ℝ)*((-1 : ℝ)*pair X 1 2)+(1157723279538041/10000000000000000 : ℝ)*((-1 : ℝ)*pair X 1 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s0_pow2 : (1 : ℝ) ^ (69/16 : ℝ) ≤ (1 : ℝ) := by
    have hpowers : (1 : ℝ)^69 ≤ (1 : ℝ)^16 := by
      have hnat : (1 : ℕ)^69*1^16 ≤ 1^16*1^69 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        1 1 1 1 69 16 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (1 : ℝ)) (X := (1 : ℝ)) (by norm_num) (by norm_num) 69 16 (by norm_num) hpowers
    exact h
  have s0_corner2a : (2 : ℝ) ≤ (5871837947492399/5000000000000000 : ℝ) ^ (69/16 : ℝ) := by
    have hpowers : (2 : ℝ)^16 ≤ (5871837947492399/5000000000000000 : ℝ)^69 := by
      have hnat : (2 : ℕ)^16*5000000000000000^69 ≤ 5871837947492399^69*1^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2 1 5871837947492399 5000000000000000 16 69 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5871837947492399/5000000000000000 : ℝ)) (X := (2 : ℝ)) (by norm_num) 69 16 (by norm_num) hpowers
    exact h
  have s0_corner2b : (3 : ℝ) ≤ (12901399174522839/10000000000000000 : ℝ) ^ (69/16 : ℝ) := by
    have hpowers : (3 : ℝ)^16 ≤ (12901399174522839/10000000000000000 : ℝ)^69 := by
      have hnat : (3 : ℕ)^16*10000000000000000^69 ≤ 12901399174522839^69*1^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        3 1 12901399174522839 10000000000000000 16 69 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (12901399174522839/10000000000000000 : ℝ)) (X := (3 : ℝ)) (by norm_num) 69 16 (by norm_num) hpowers
    exact h
  have major_s0_2 : P 2 ≤ ((-1 : ℝ)*(X 0 2+X 1 2))+(871837947492399/5000000000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 1 0))+(1157723279538041/10000000000000000 : ℝ)*((1 : ℝ)*(X 0 1+X 1 1)) := by
    have hh := chart_majorant (a := (69/16 : ℝ)) (rho := (1 : ℝ)) (alpha := (871837947492399/5000000000000000 : ℝ)) (beta := (1157723279538041/10000000000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s0_pow2,s0_corner2a]) (by linarith only [s0_pow2,s0_corner2b])
      X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, false, false], ![true, true, false]] hX 2 (by
        change ((1 : ℝ)*pair X 2 0) ≤ (1 : ℝ)*((-1 : ℝ)*pair X 2 2)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [order2.2.2])
    change lpNorm p (pair X 2) ≤ ((-1 : ℝ)*pair X 2 2)+(871837947492399/5000000000000000 : ℝ)*((1 : ℝ)*pair X 2 0)+(1157723279538041/10000000000000000 : ℝ)*((1 : ℝ)*pair X 2 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have sp_s0_0 : ((-1047235059/5000000000 : ℝ)*X 0 0+(-2138697351/5000000000 : ℝ)*X 0 1+(-6177770713/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c309070_s0_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_1 : ((772221321/1250000000 : ℝ)*X 1 0+(1069348693/2500000000 : ℝ)*X 1 1+(-2094470231/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c309070_s0_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_6 : ((2598176821/5000000000 : ℝ)*X 0 0+(-560526871/2500000000 : ℝ)*X 0 1+(-5196353849/10000000000 : ℝ)*X 0 2+(2598176821/5000000000 : ℝ)*X 1 0+(-560526871/2500000000 : ℝ)*X 1 1+(-5196353849/10000000000 : ℝ)*X 1 2+(2598176821/5000000000 : ℝ)*X 2 0+(-560526871/2500000000 : ℝ)*X 2 1+(-5196353849/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c309070_s0_6 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_7 : ((-195608201/1000000000 : ℝ)*X 0 0+(-281799809/625000000 : ℝ)*X 0 1+(-758469671/1250000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c309070_s0_7 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_8 : ((153165837/250000000 : ℝ)*X 1 0+(4509001653/10000000000 : ℝ)*X 1 1+(-374566309/2000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c309070_s0_8 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_9 : ((4011980511/10000000000 : ℝ)*X 2 0+(-14653201/31250000 : ℝ)*X 2 1+(165788061/400000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c309070_s0_9 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_13 : ((1041407021/2000000000 : ℝ)*X 0 0+(-47520339/250000000 : ℝ)*X 0 1+(-1360941677/2500000000 : ℝ)*X 0 2+(1041407021/2000000000 : ℝ)*X 1 0+(-47520339/250000000 : ℝ)*X 1 1+(-1360941677/2500000000 : ℝ)*X 1 2+(1041407021/2000000000 : ℝ)*X 2 0+(-47520339/250000000 : ℝ)*X 2 1+(-1360941677/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c309070_s0_13 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_14 : ((-1896345563/10000000000 : ℝ)*X 0 0+(-4072947513/10000000000 : ℝ)*X 0 1+(-1299818979/2000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c309070_s0_14 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_15 : ((3134665151/5000000000 : ℝ)*X 1 0+(877019681/2000000000 : ℝ)*X 1 1+(-457335217/2500000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c309070_s0_15 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_16 : ((64393573/156250000 : ℝ)*X 2 0+(-1001958417/2000000000 : ℝ)*X 2 1+(3692573291/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c309070_s0_16 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_20 : ((156354393/312500000 : ℝ)*X 0 0+(-495181189/2500000000 : ℝ)*X 0 1+(-223368699/400000000 : ℝ)*X 0 2+(156354393/312500000 : ℝ)*X 1 0+(-495181189/2500000000 : ℝ)*X 1 1+(-223368699/400000000 : ℝ)*X 1 2+(156354393/312500000 : ℝ)*X 2 0+(-495181189/2500000000 : ℝ)*X 2 1+(-223368699/400000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c309070_s0_20 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_21 : ((-73637641/400000000 : ℝ)*X 0 0+(-445343127/1000000000 : ℝ)*X 0 1+(-6199547223/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c309070_s0_21 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_22 : ((3244832589/5000000000 : ℝ)*X 1 0+(102645511/250000000 : ℝ)*X 1 1+(-1868586783/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c309070_s0_22 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_23 : ((459864449/1250000000 : ℝ)*X 2 0+(-1272201029/2500000000 : ℝ)*X 2 1+(202515387/500000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c309070_s0_23 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_27 : ((2804657949/5000000000 : ℝ)*X 0 0+(-2029217469/10000000000 : ℝ)*X 0 1+(-988058763/2000000000 : ℝ)*X 0 2+(2804657949/5000000000 : ℝ)*X 1 0+(-2029217469/10000000000 : ℝ)*X 1 1+(-988058763/2000000000 : ℝ)*X 1 2+(2804657949/5000000000 : ℝ)*X 2 0+(-2029217469/10000000000 : ℝ)*X 2 1+(-988058763/2000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c309070_s0_27 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have ratio_s0_0 : (0 : ℝ) ≤ ((10789/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(10789/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (39320617482518899330701/5000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (226834002423/50000000000 : ℝ)*(base39) + (169871/125000000000 : ℝ)*(base49) + (2324394422001/1000000000000 : ℝ)*(base59) + (15894615325913/1000000000000 : ℝ)*(major_s0_0) + (15894615325913/1000000000000 : ℝ)*(major_s0_1) + (15894615325913/1000000000000 : ℝ)*(major_s0_2) + (23560009/250000000000 : ℝ)*(sp_s0_1) + (30290039/500000000000 : ℝ)*(sp_s0_6) + (21808119861431/1000000000000 : ℝ)*(sp_s0_7) + (5452006405349/250000000000 : ℝ)*(sp_s0_8) + (21808038366199/1000000000000 : ℝ)*(sp_s0_9) + (9980894365077/1000000000000 : ℝ)*(sp_s0_13) + (153223861/1000000000000 : ℝ)*(sp_s0_20) + (1273363/15625000000 : ℝ)*(sp_s0_23) + (1247638521127/125000000000 : ℝ)*(f.failure) + (21808119861431/1000000000000 : ℝ)*(f.sum) + (5176571866914141/10000000000000000000000000000 : ℝ)*base63 + (4312770948556433/10000000000000000000000000000 : ℝ)*base65 + (353051814735287/5000000000000000000000000000 : ℝ)*base66 + (2677314837264713/5000000000000000000000000000 : ℝ)*base68 + (737869655027007/10000000000000000000000000000 : ℝ)*base71 + (4874506145556433/10000000000000000000000000000 : ℝ)*base73 + (5519985573443567/10000000000000000000000000000 : ℝ)*base75 + (220144834764713/5000000000000000000000000000 : ℝ)*base76 + (3364926904085859/10000000000000000000000000000 : ℝ)*base79 + (1/1000000000000 : ℝ)*base83 + (1131/12500000000000000 : ℝ)*base86 + (1131/12500000000000000 : ℝ)*base88 + (1131/12500000000000000 : ℝ)*base90 + hcertificate_margin
  have ratio_s0_1 : (0 : ℝ) ≤ ((-20421/100000 : ℝ)*X 0 1+(1 : ℝ)*X 0 2+(-20421/100000 : ℝ)*X 2 1+(1 : ℝ)*X 2 2) := by
    have hcertificate_margin : (0 : ℝ) ≤ (79127154014199998495709/5000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (4155398886747/1000000000000 : ℝ)*(base39) + (8446621367/125000000000 : ℝ)*(base49) + (2751942524297/1000000000000 : ℝ)*(base59) + (14705734676621/1000000000000 : ℝ)*(major_s0_0) + (14705734676621/1000000000000 : ℝ)*(major_s0_1) + (14705734676621/1000000000000 : ℝ)*(major_s0_2) + (118849403/1000000000000 : ℝ)*(sp_s0_0) + (44537661/1000000000000 : ℝ)*(sp_s0_1) + (81021407/500000000000 : ℝ)*(sp_s0_9) + (20176800981939/1000000000000 : ℝ)*(sp_s0_14) + (5044172204109/250000000000 : ℝ)*(sp_s0_15) + (1261047361783/62500000000 : ℝ)*(sp_s0_16) + (9234544246749/1000000000000 : ℝ)*(sp_s0_20) + (93238623/500000000000 : ℝ)*(sp_s0_22) + (9234544246749/1000000000000 : ℝ)*(f.failure) + (10088459915671/500000000000 : ℝ)*(f.sum) + (2707859625168097/10000000000000000000000000000 : ℝ)*base63 + (1790199740160539/10000000000000000000000000000 : ℝ)*base64 + (3885198861003779/5000000000000000000000000000 : ℝ)*base66 + (797019954503779/5000000000000000000000000000 : ℝ)*base69 + (1793340775847019/10000000000000000000000000000 : ℝ)*base71 + (2311694065160539/10000000000000000000000000000 : ℝ)*base72 + (8334508403160539/10000000000000000000000000000 : ℝ)*base75 + (2688286077496221/5000000000000000000000000000 : ℝ)*base76 + (1313420938831903/10000000000000000000000000000 : ℝ)*base79 + (1/1000000000000 : ℝ)*base83 + (61997/100000000000000000 : ℝ)*base86 + (61997/100000000000000000 : ℝ)*base88 + (61997/100000000000000000 : ℝ)*base90 + hcertificate_margin
  have ratio_s0_2 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-991/5000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-991/5000 : ℝ)*X 1 2) := by
    have hcertificate_margin : (0 : ℝ) ≤ (493184136925999767369/125000000000000000000000000 : ℝ) := by norm_num
    linear_combination (1113328633833/250000000000 : ℝ)*(base39) + (99673063321/250000000000 : ℝ)*(base49) + (533699904787/250000000000 : ℝ)*(base59) + (1464486546823/100000000000 : ℝ)*(major_s0_0) + (1464486546823/100000000000 : ℝ)*(major_s0_1) + (1464486546823/100000000000 : ℝ)*(major_s0_2) + (2188797/200000000000 : ℝ)*(sp_s0_6) + (94565941/1000000000000 : ℝ)*(sp_s0_7) + (6387951/250000000000 : ℝ)*(sp_s0_15) + (4941951/200000000000 : ℝ)*(sp_s0_16) + (10046656975759/500000000000 : ℝ)*(sp_s0_21) + (10046691482827/500000000000 : ℝ)*(sp_s0_22) + (2511672975963/125000000000 : ℝ)*(sp_s0_23) + (4598155079927/500000000000 : ℝ)*(sp_s0_27) + (9196321103839/1000000000000 : ℝ)*(f.failure) + (10046704258729/500000000000 : ℝ)*(f.sum) + (128382853803011/1000000000000000000000000000 : ℝ)*base63 + (454901299193743/1000000000000000000000000000 : ℝ)*base65 + (244285903751623/500000000000000000000000000 : ℝ)*base67 + (70500375998377/500000000000000000000000000 : ℝ)*base69 + (416819144990497/1000000000000000000000000000 : ℝ)*base71 + (268468420906257/1000000000000000000000000000 : ℝ)*base72 + (188950595193743/1000000000000000000000000000 : ℝ)*base74 + (169482155348377/500000000000000000000000000 : ℝ)*base77 + (383141483003011/1000000000000000000000000000 : ℝ)*base78 + (1/1000000000000 : ℝ)*base81 + (1/1000000000000 : ℝ)*base85 + (49233/100000000000000000 : ℝ)*base87 + (49233/100000000000000000 : ℝ)*base89 + (49233/100000000000000000 : ℝ)*base91 + hcertificate_margin
  have s1_pow0 : (10789/100000 : ℝ) ^ (69/16 : ℝ) ≤ (168916239317411/2500000000000000000 : ℝ) := by
    have hpowers : (10789/100000 : ℝ)^69 ≤ (168916239317411/2500000000000000000 : ℝ)^16 := by
      have hnat : (10789 : ℕ)^69*2500000000000000000^16 ≤ 168916239317411^16*100000^69 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        10789 100000 168916239317411 2500000000000000000 69 16 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (10789/100000 : ℝ)) (X := (168916239317411/2500000000000000000 : ℝ)) (by norm_num) (by norm_num) 69 16 (by norm_num) hpowers
    exact h
  have s1_corner0a : (2500168916239317411/2500000000000000000 : ℝ) ≤ (2500039167966657/2500000000000000 : ℝ) ^ (69/16 : ℝ) := by
    have hpowers : (2500168916239317411/2500000000000000000 : ℝ)^16 ≤ (2500039167966657/2500000000000000 : ℝ)^69 := by
      have hnat : (2500168916239317411 : ℕ)^16*2500000000000000^69 ≤ 2500039167966657^69*2500000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2500168916239317411 2500000000000000000 2500039167966657 2500000000000000 16 69 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2500039167966657/2500000000000000 : ℝ)) (X := (2500168916239317411/2500000000000000000 : ℝ)) (by norm_num) 69 16 (by norm_num) hpowers
    exact h
  have s1_corner0b : (1250168916239317411/1250000000000000000 : ℝ) ≤ (10000313335602919/10000000000000000 : ℝ) ^ (69/16 : ℝ) := by
    have hpowers : (1250168916239317411/1250000000000000000 : ℝ)^16 ≤ (10000313335602919/10000000000000000 : ℝ)^69 := by
      have hnat : (1250168916239317411 : ℕ)^16*10000000000000000^69 ≤ 10000313335602919^69*1250000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        1250168916239317411 1250000000000000000 10000313335602919 10000000000000000 16 69 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10000313335602919/10000000000000000 : ℝ)) (X := (1250168916239317411/1250000000000000000 : ℝ)) (by norm_num) 69 16 (by norm_num) hpowers
    exact h
  have major_s1_0 : P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0))+(39167966657/269725000000000 : ℝ)*((1 : ℝ)*(X 1 1+X 2 1))+(156663736291/1078900000000000 : ℝ)*((1 : ℝ)*(X 1 2+X 2 2)) := by
    have hh := chart_majorant (a := (69/16 : ℝ)) (rho := (10789/100000 : ℝ)) (alpha := (39167966657/269725000000000 : ℝ)) (beta := (156663736291/1078900000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s1_pow0,s1_corner0a]) (by linarith only [s1_pow0,s1_corner0b])
      X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, false, false], ![true, true, false]] hX 0 (by
        change ((1 : ℝ)*pair X 0 1) ≤ (10789/100000 : ℝ)*((1 : ℝ)*pair X 0 0)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s0_0])
    change lpNorm p (pair X 0) ≤ ((1 : ℝ)*pair X 0 0)+(39167966657/269725000000000 : ℝ)*((1 : ℝ)*pair X 0 1)+(156663736291/1078900000000000 : ℝ)*((1 : ℝ)*pair X 0 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s1_pow1 : (20421/100000 : ℝ) ^ (69/16 : ℝ) ≤ (5292697705457539/5000000000000000000 : ℝ) := by
    have hpowers : (20421/100000 : ℝ)^69 ≤ (5292697705457539/5000000000000000000 : ℝ)^16 := by
      have hnat : (20421 : ℕ)^69*5000000000000000000^16 ≤ 5292697705457539^16*100000^69 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        20421 100000 5292697705457539 5000000000000000000 69 16 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (20421/100000 : ℝ)) (X := (5292697705457539/5000000000000000000 : ℝ)) (by norm_num) (by norm_num) 69 16 (by norm_num) hpowers
    exact h
  have s1_corner1a : (5005292697705457539/5000000000000000000 : ℝ) ≤ (5001226793588553/5000000000000000 : ℝ) ^ (69/16 : ℝ) := by
    have hpowers : (5005292697705457539/5000000000000000000 : ℝ)^16 ≤ (5001226793588553/5000000000000000 : ℝ)^69 := by
      have hnat : (5005292697705457539 : ℕ)^16*5000000000000000^69 ≤ 5001226793588553^69*5000000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        5005292697705457539 5000000000000000000 5001226793588553 5000000000000000 16 69 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5001226793588553/5000000000000000 : ℝ)) (X := (5005292697705457539/5000000000000000000 : ℝ)) (by norm_num) 69 16 (by norm_num) hpowers
    exact h
  have s1_corner1b : (2505292697705457539/2500000000000000000 : ℝ) ≤ (5002452591153481/5000000000000000 : ℝ) ^ (69/16 : ℝ) := by
    have hpowers : (2505292697705457539/2500000000000000000 : ℝ)^16 ≤ (5002452591153481/5000000000000000 : ℝ)^69 := by
      have hnat : (2505292697705457539 : ℕ)^16*5000000000000000^69 ≤ 5002452591153481^69*2500000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2505292697705457539 2500000000000000000 5002452591153481 5000000000000000 16 69 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5002452591153481/5000000000000000 : ℝ)) (X := (2505292697705457539/2500000000000000000 : ℝ)) (by norm_num) 69 16 (by norm_num) hpowers
    exact h
  have major_s1_1 : P 1 ≤ ((-1 : ℝ)*(X 0 1+X 2 1))+(1226793588553/1021050000000000 : ℝ)*((-1 : ℝ)*(X 0 2+X 2 2))+(2394135869/1994238281250 : ℝ)*((-1 : ℝ)*(X 0 0+X 2 0)) := by
    have hh := chart_majorant (a := (69/16 : ℝ)) (rho := (20421/100000 : ℝ)) (alpha := (1226793588553/1021050000000000 : ℝ)) (beta := (2394135869/1994238281250 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s1_pow1,s1_corner1a]) (by linarith only [s1_pow1,s1_corner1b])
      X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, false, false], ![true, true, false]] hX 1 (by
        change ((-1 : ℝ)*pair X 1 2) ≤ (20421/100000 : ℝ)*((-1 : ℝ)*pair X 1 1)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s0_1])
    change lpNorm p (pair X 1) ≤ ((-1 : ℝ)*pair X 1 1)+(1226793588553/1021050000000000 : ℝ)*((-1 : ℝ)*pair X 1 2)+(2394135869/1994238281250 : ℝ)*((-1 : ℝ)*pair X 1 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s1_pow2 : (991/5000 : ℝ) ^ (69/16 : ℝ) ≤ (93059237829555899/100000000000000000000 : ℝ) := by
    have hpowers : (991/5000 : ℝ)^69 ≤ (93059237829555899/100000000000000000000 : ℝ)^16 := by
      have hnat : (991 : ℕ)^69*100000000000000000000^16 ≤ 93059237829555899^16*5000^69 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        991 5000 93059237829555899 100000000000000000000 69 16 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (991/5000 : ℝ)) (X := (93059237829555899/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 69 16 (by norm_num) hpowers
    exact h
  have s1_corner2a : (100093059237829555899/100000000000000000000 : ℝ) ≤ (5001078562278907/5000000000000000 : ℝ) ^ (69/16 : ℝ) := by
    have hpowers : (100093059237829555899/100000000000000000000 : ℝ)^16 ≤ (5001078562278907/5000000000000000 : ℝ)^69 := by
      have hnat : (100093059237829555899 : ℕ)^16*5000000000000000^69 ≤ 5001078562278907^69*100000000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        100093059237829555899 100000000000000000000 5001078562278907 5000000000000000 16 69 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5001078562278907/5000000000000000 : ℝ)) (X := (100093059237829555899/100000000000000000000 : ℝ)) (by norm_num) 69 16 (by norm_num) hpowers
    exact h
  have s1_corner2b : (50093059237829555899/50000000000000000000 : ℝ) ≤ (10004312709180049/10000000000000000 : ℝ) ^ (69/16 : ℝ) := by
    have hpowers : (50093059237829555899/50000000000000000000 : ℝ)^16 ≤ (10004312709180049/10000000000000000 : ℝ)^69 := by
      have hnat : (50093059237829555899 : ℕ)^16*10000000000000000^69 ≤ 10004312709180049^69*50000000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50093059237829555899 50000000000000000000 10004312709180049 10000000000000000 16 69 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10004312709180049/10000000000000000 : ℝ)) (X := (50093059237829555899/50000000000000000000 : ℝ)) (by norm_num) 69 16 (by norm_num) hpowers
    exact h
  have major_s1_2 : P 2 ≤ ((-1 : ℝ)*(X 0 2+X 1 2))+(1078562278907/991000000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 1 0))+(431116924447/396400000000000 : ℝ)*((1 : ℝ)*(X 0 1+X 1 1)) := by
    have hh := chart_majorant (a := (69/16 : ℝ)) (rho := (991/5000 : ℝ)) (alpha := (1078562278907/991000000000000 : ℝ)) (beta := (431116924447/396400000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s1_pow2,s1_corner2a]) (by linarith only [s1_pow2,s1_corner2b])
      X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, false, false], ![true, true, false]] hX 2 (by
        change ((1 : ℝ)*pair X 2 0) ≤ (991/5000 : ℝ)*((-1 : ℝ)*pair X 2 2)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s0_2])
    change lpNorm p (pair X 2) ≤ ((-1 : ℝ)*pair X 2 2)+(1078562278907/991000000000000 : ℝ)*((1 : ℝ)*pair X 2 0)+(431116924447/396400000000000 : ℝ)*((1 : ℝ)*pair X 2 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have sp_s1_0 : ((-3397246273/10000000000 : ℝ)*X 0 0+(-413056811/1000000000 : ℝ)*X 0 1+(-5265568977/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c309070_s1_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_1 : ((5265181077/10000000000 : ℝ)*X 1 0+(165244757/400000000 : ℝ)*X 1 1+(-3397104283/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c309070_s1_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_2 : ((1996097287/5000000000 : ℝ)*X 2 0+(-2426970297/5000000000 : ℝ)*X 2 1+(498936931/1250000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c309070_s1_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_6 : ((230379801/500000000 : ℝ)*X 0 0+(-3615170463/10000000000 : ℝ)*X 0 1+(-2304274973/5000000000 : ℝ)*X 0 2+(230379801/500000000 : ℝ)*X 1 0+(-3615170463/10000000000 : ℝ)*X 1 1+(-2304274973/5000000000 : ℝ)*X 1 2+(230379801/500000000 : ℝ)*X 2 0+(-3615170463/10000000000 : ℝ)*X 2 1+(-2304274973/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c309070_s1_6 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have hsep : (-327741/50000 : ℝ) < ((-159247/100000 : ℝ)*P 0+(-159247/100000 : ℝ)*P 1+(-159247/100000 : ℝ)*P 2+(1 : ℝ)*T) := by
    have hcertificate_margin : (-327741/50000 : ℝ) < (-94004524284953190871145685259358537/14555951298600000000000000000000000 : ℝ) := by norm_num
    linear_combination (1053033/1000000000000 : ℝ)*(base1) + (511427/500000000000 : ℝ)*(base22) + (129221/250000000000 : ℝ)*(base25) + (117177992877/200000000000 : ℝ)*(base39) + (7432258517/40000000000 : ℝ)*(base40) + (270393875253/1000000000000 : ℝ)*(base49) + (729179/1000000000000 : ℝ)*(base54) + (85006718271/250000000000 : ℝ)*(base59) + (159247/100000 : ℝ)*(major_s1_0) + (159247/100000 : ℝ)*(major_s1_1) + (1592469270821/1000000000000 : ℝ)*(major_s1_2) + (215271788929/100000000000 : ℝ)*(sp_s1_0) + (2152716836257/1000000000000 : ℝ)*(sp_s1_1) + (2152714567339/1000000000000 : ℝ)*(sp_s1_2) + (249999554447/250000000000 : ℝ)*(sp_s1_6) + (2152716836257/1000000000000 : ℝ)*(f.sum) + (9743043189687175387/20237211000000000000000000000000 : ℝ)*base63 + (83497453166853/396400000000000000000000000 : ℝ)*base64 + (11828951991269/102105000000000000000000000 : ℝ)*base67 + (30453614733253/991000000000000000000000000 : ℝ)*base68 + (2872168159918452017/4276759600000000000000000000000 : ℝ)*base70 + (82461253023231/107890000000000000000000000 : ℝ)*base73 + (61092224136167/102105000000000000000000000 : ℝ)*base75 + (8273547973931/10789000000000000000000000 : ℝ)*base76 + (161124866297757709/137701355625000000000000000000 : ℝ)*base79 + (1/1000000000000 : ℝ)*base84 + hcertificate_margin
  linarith only [hsep,f.failure]

end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4
theorem coarse_distinct_p009_b032 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ))
    (c : Fin 88) (hlo : 70 ≤ c.val) (hhi : c.val < 71)
    (hn63 : c ≠ 63) (hn87 : c ≠ 87)
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (159247/100000 : ℝ) (91323/50000 : ℝ) (77509/100000 : ℝ) X (distinctOrders c) (distinctSigns c)) : False := by
  have hc : c=70 := by omega
  rcases hc with rfl
  · exact collision_c309070 p hpa (by linarith only [hpb]) X hX

end HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem solution (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ))
    (c : Fin 88) (hlo : 70 ≤ c.val) (hhi : c.val < 71)
    (hn63 : c ≠ 63) (hn87 : c ≠ 87)
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (159247/100000 : ℝ) (91323/50000 : ℝ) (77509/100000 : ℝ) X (distinctOrders c) (distinctSigns c)) : False := by
  exact HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p009_b032 p hpa hpb c hlo hhi hn63 hn87 X hX

#print axioms solution
