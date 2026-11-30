-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p001_b013
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T14:16:25.59934+00:00
-- url     : https://prove2.me/submissions/050f3896-2406-4ada-969a-3fa01e27b790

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
theorem collision_support_c301025_s0_0 (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-2786177891/5000000000 : ℝ)*x 0 + (3233201591/10000000000 : ℝ)*x 1 + (839216289/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2786177891/5000000000 : ℝ)^65 ≤ (46037607228491/100000000000000 : ℝ)^49 := by
    have hnat : (2786177891 : ℕ)^65*100000000000000^49 ≤ 46037607228491^49*5000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2786177891 5000000000 46037607228491 100000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3233201591/10000000000 : ℝ)^65 ≤ (22362114997859/100000000000000 : ℝ)^49 := by
    have hnat : (3233201591 : ℕ)^65*100000000000000^49 ≤ 22362114997859^49*10000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3233201591 10000000000 22362114997859 100000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (839216289/2000000000 : ℝ)^65 ≤ (31600277753701/100000000000000 : ℝ)^49 := by
    have hnat : (839216289 : ℕ)^65*100000000000000^49 ≤ 31600277753701^49*2000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      839216289 2000000000 31600277753701 100000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (65/16 : ℝ)) 65 49 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-2786177891/5000000000 : ℝ), (3233201591/10000000000 : ℝ), (839216289/2000000000 : ℝ)] ![(46037607228491/100000000000000 : ℝ), (22362114997859/100000000000000 : ℝ), (31600277753701/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-2786177891/5000000000 : ℝ)|^65 ≤ (46037607228491/100000000000000 : ℝ)^49
        have hw : |(-2786177891/5000000000 : ℝ)|=(2786177891/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3233201591/10000000000 : ℝ)|^65 ≤ (22362114997859/100000000000000 : ℝ)^49
        have hw : |(3233201591/10000000000 : ℝ)|=(3233201591/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(839216289/2000000000 : ℝ)|^65 ≤ (31600277753701/100000000000000 : ℝ)^49
        have hw : |(839216289/2000000000 : ℝ)|=(839216289/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c301025_s0_1 (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ)) (x : Fin 3 → ℝ) :
    (4760452391/10000000000 : ℝ)*x 0 + (-172632353/625000000 : ℝ)*x 1 + (1086202411/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4760452391/10000000000 : ℝ)^65 ≤ (18679296183111/50000000000000 : ℝ)^49 := by
    have hnat : (4760452391 : ℕ)^65*50000000000000^49 ≤ 18679296183111^49*10000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4760452391 10000000000 18679296183111 50000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (172632353/625000000 : ℝ)^65 ≤ (907320329057/5000000000000 : ℝ)^49 := by
    have hnat : (172632353 : ℕ)^65*5000000000000^49 ≤ 907320329057^49*625000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      172632353 625000000 907320329057 5000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1086202411/2000000000 : ℝ)^65 ≤ (8899000207611/20000000000000 : ℝ)^49 := by
    have hnat : (1086202411 : ℕ)^65*20000000000000^49 ≤ 8899000207611^49*2000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1086202411 2000000000 8899000207611 20000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (65/16 : ℝ)) 65 49 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4760452391/10000000000 : ℝ), (-172632353/625000000 : ℝ), (1086202411/2000000000 : ℝ)] ![(18679296183111/50000000000000 : ℝ), (907320329057/5000000000000 : ℝ), (8899000207611/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4760452391/10000000000 : ℝ)|^65 ≤ (18679296183111/50000000000000 : ℝ)^49
        have hw : |(4760452391/10000000000 : ℝ)|=(4760452391/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-172632353/625000000 : ℝ)|^65 ≤ (907320329057/5000000000000 : ℝ)^49
        have hw : |(-172632353/625000000 : ℝ)|=(172632353/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1086202411/2000000000 : ℝ)|^65 ≤ (8899000207611/20000000000000 : ℝ)^49
        have hw : |(1086202411/2000000000 : ℝ)|=(1086202411/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c301025_s0_2 (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ)) (x : Fin 3 → ℝ) :
    (877219489/2500000000 : ℝ)*x 0 + (3353020079/5000000000 : ℝ)*x 1 + (-1268818643/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (877219489/2500000000 : ℝ)^65 ≤ (2492595333023/10000000000000 : ℝ)^49 := by
    have hnat : (877219489 : ℕ)^65*10000000000000^49 ≤ 2492595333023^49*2500000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      877219489 2500000000 2492595333023 10000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3353020079/5000000000 : ℝ)^65 ≤ (29428765189353/50000000000000 : ℝ)^49 := by
    have hnat : (3353020079 : ℕ)^65*50000000000000^49 ≤ 29428765189353^49*5000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3353020079 5000000000 29428765189353 50000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1268818643/5000000000 : ℝ)^65 ≤ (16216516271043/100000000000000 : ℝ)^49 := by
    have hnat : (1268818643 : ℕ)^65*100000000000000^49 ≤ 16216516271043^49*5000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1268818643 5000000000 16216516271043 100000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (65/16 : ℝ)) 65 49 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(877219489/2500000000 : ℝ), (3353020079/5000000000 : ℝ), (-1268818643/5000000000 : ℝ)] ![(2492595333023/10000000000000 : ℝ), (29428765189353/50000000000000 : ℝ), (16216516271043/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(877219489/2500000000 : ℝ)|^65 ≤ (2492595333023/10000000000000 : ℝ)^49
        have hw : |(877219489/2500000000 : ℝ)|=(877219489/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3353020079/5000000000 : ℝ)|^65 ≤ (29428765189353/50000000000000 : ℝ)^49
        have hw : |(3353020079/5000000000 : ℝ)|=(3353020079/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1268818643/5000000000 : ℝ)|^65 ≤ (16216516271043/100000000000000 : ℝ)^49
        have hw : |(-1268818643/5000000000 : ℝ)|=(1268818643/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c301025_s0_7 (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-1425799867/2500000000 : ℝ)*x 0 + (1512434537/5000000000 : ℝ)*x 1 + (66268799/156250000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1425799867/2500000000 : ℝ)^65 ≤ (47477058696961/100000000000000 : ℝ)^49 := by
    have hnat : (1425799867 : ℕ)^65*100000000000000^49 ≤ 47477058696961^49*2500000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1425799867 2500000000 47477058696961 100000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1512434537/5000000000 : ℝ)^65 ≤ (20471109622869/100000000000000 : ℝ)^49 := by
    have hnat : (1512434537 : ℕ)^65*100000000000000^49 ≤ 20471109622869^49*5000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1512434537 5000000000 20471109622869 100000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (66268799/156250000 : ℝ)^65 ≤ (16025915828823/50000000000000 : ℝ)^49 := by
    have hnat : (66268799 : ℕ)^65*50000000000000^49 ≤ 16025915828823^49*156250000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      66268799 156250000 16025915828823 50000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (65/16 : ℝ)) 65 49 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1425799867/2500000000 : ℝ), (1512434537/5000000000 : ℝ), (66268799/156250000 : ℝ)] ![(47477058696961/100000000000000 : ℝ), (20471109622869/100000000000000 : ℝ), (16025915828823/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1425799867/2500000000 : ℝ)|^65 ≤ (47477058696961/100000000000000 : ℝ)^49
        have hw : |(-1425799867/2500000000 : ℝ)|=(1425799867/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1512434537/5000000000 : ℝ)|^65 ≤ (20471109622869/100000000000000 : ℝ)^49
        have hw : |(1512434537/5000000000 : ℝ)|=(1512434537/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(66268799/156250000 : ℝ)|^65 ≤ (16025915828823/50000000000000 : ℝ)^49
        have hw : |(66268799/156250000 : ℝ)|=(66268799/156250000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c301025_s0_8 (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ)) (x : Fin 3 → ℝ) :
    (4662049481/10000000000 : ℝ)*x 0 + (-2472662823/10000000000 : ℝ)*x 1 + (5749975347/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4662049481/10000000000 : ℝ)^65 ≤ (36337670613263/100000000000000 : ℝ)^49 := by
    have hnat : (4662049481 : ℕ)^65*100000000000000^49 ≤ 36337670613263^49*10000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4662049481 10000000000 36337670613263 100000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2472662823/10000000000 : ℝ)^65 ≤ (15668039659361/100000000000000 : ℝ)^49 := by
    have hnat : (2472662823 : ℕ)^65*100000000000000^49 ≤ 15668039659361^49*10000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2472662823 10000000000 15668039659361 100000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5749975347/10000000000 : ℝ)^65 ≤ (47994289721141/100000000000000 : ℝ)^49 := by
    have hnat : (5749975347 : ℕ)^65*100000000000000^49 ≤ 47994289721141^49*10000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5749975347 10000000000 47994289721141 100000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (65/16 : ℝ)) 65 49 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4662049481/10000000000 : ℝ), (-2472662823/10000000000 : ℝ), (5749975347/10000000000 : ℝ)] ![(36337670613263/100000000000000 : ℝ), (15668039659361/100000000000000 : ℝ), (47994289721141/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4662049481/10000000000 : ℝ)|^65 ≤ (36337670613263/100000000000000 : ℝ)^49
        have hw : |(4662049481/10000000000 : ℝ)|=(4662049481/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2472662823/10000000000 : ℝ)|^65 ≤ (15668039659361/100000000000000 : ℝ)^49
        have hw : |(-2472662823/10000000000 : ℝ)|=(2472662823/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5749975347/10000000000 : ℝ)|^65 ≤ (47994289721141/100000000000000 : ℝ)^49
        have hw : |(5749975347/10000000000 : ℝ)|=(5749975347/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c301025_s0_9 (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ)) (x : Fin 3 → ℝ) :
    (658106591/2000000000 : ℝ)*x 0 + (3502368957/5000000000 : ℝ)*x 1 + (-147665947/625000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (658106591/2000000000 : ℝ)^65 ≤ (22889636504263/100000000000000 : ℝ)^49 := by
    have hnat : (658106591 : ℕ)^65*100000000000000^49 ≤ 22889636504263^49*2000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      658106591 2000000000 22889636504263 100000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3502368957/5000000000 : ℝ)^65 ≤ (31180107937503/50000000000000 : ℝ)^49 := by
    have hnat : (3502368957 : ℕ)^65*50000000000000^49 ≤ 31180107937503^49*5000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3502368957 5000000000 31180107937503 50000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (147665947/625000000 : ℝ)^65 ≤ (184376844999/1250000000000 : ℝ)^49 := by
    have hnat : (147665947 : ℕ)^65*1250000000000^49 ≤ 184376844999^49*625000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      147665947 625000000 184376844999 1250000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (65/16 : ℝ)) 65 49 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(658106591/2000000000 : ℝ), (3502368957/5000000000 : ℝ), (-147665947/625000000 : ℝ)] ![(22889636504263/100000000000000 : ℝ), (31180107937503/50000000000000 : ℝ), (184376844999/1250000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(658106591/2000000000 : ℝ)|^65 ≤ (22889636504263/100000000000000 : ℝ)^49
        have hw : |(658106591/2000000000 : ℝ)|=(658106591/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3502368957/5000000000 : ℝ)|^65 ≤ (31180107937503/50000000000000 : ℝ)^49
        have hw : |(3502368957/5000000000 : ℝ)|=(3502368957/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-147665947/625000000 : ℝ)|^65 ≤ (184376844999/1250000000000 : ℝ)^49
        have hw : |(-147665947/625000000 : ℝ)|=(147665947/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c301025_s0_12 (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ)) (x : Fin 3 → ℝ) :
    (1197731777/5000000000 : ℝ)*x 0 + (1019870921/2000000000 : ℝ)*x 1 + (5390063851/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1197731777/5000000000 : ℝ)^65 ≤ (187780839453/1250000000000 : ℝ)^49 := by
    have hnat : (1197731777 : ℕ)^65*1250000000000^49 ≤ 187780839453^49*5000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1197731777 5000000000 187780839453 1250000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1019870921/2000000000 : ℝ)^65 ≤ (40927006183157/100000000000000 : ℝ)^49 := by
    have hnat : (1019870921 : ℕ)^65*100000000000000^49 ≤ 40927006183157^49*2000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1019870921 2000000000 40927006183157 100000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5390063851/10000000000 : ℝ)^65 ≤ (8810105328703/20000000000000 : ℝ)^49 := by
    have hnat : (5390063851 : ℕ)^65*20000000000000^49 ≤ 8810105328703^49*10000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5390063851 10000000000 8810105328703 20000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (65/16 : ℝ)) 65 49 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1197731777/5000000000 : ℝ), (1019870921/2000000000 : ℝ), (5390063851/10000000000 : ℝ)] ![(187780839453/1250000000000 : ℝ), (40927006183157/100000000000000 : ℝ), (8810105328703/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1197731777/5000000000 : ℝ)|^65 ≤ (187780839453/1250000000000 : ℝ)^49
        have hw : |(1197731777/5000000000 : ℝ)|=(1197731777/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1019870921/2000000000 : ℝ)|^65 ≤ (40927006183157/100000000000000 : ℝ)^49
        have hw : |(1019870921/2000000000 : ℝ)|=(1019870921/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5390063851/10000000000 : ℝ)|^65 ≤ (8810105328703/20000000000000 : ℝ)^49
        have hw : |(5390063851/10000000000 : ℝ)|=(5390063851/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c301025_s0_13 (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-703394859/1250000000 : ℝ)*x 0 + (2921408459/10000000000 : ℝ)*x 1 + (4415748827/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (703394859/1250000000 : ℝ)^65 ≤ (11659796145447/25000000000000 : ℝ)^49 := by
    have hnat : (703394859 : ℕ)^65*25000000000000^49 ≤ 11659796145447^49*1250000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      703394859 1250000000 11659796145447 25000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2921408459/10000000000 : ℝ)^65 ≤ (9773763085143/50000000000000 : ℝ)^49 := by
    have hnat : (2921408459 : ℕ)^65*50000000000000^49 ≤ 9773763085143^49*10000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2921408459 10000000000 9773763085143 50000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4415748827/10000000000 : ℝ)^65 ≤ (16906644612677/50000000000000 : ℝ)^49 := by
    have hnat : (4415748827 : ℕ)^65*50000000000000^49 ≤ 16906644612677^49*10000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4415748827 10000000000 16906644612677 50000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (65/16 : ℝ)) 65 49 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-703394859/1250000000 : ℝ), (2921408459/10000000000 : ℝ), (4415748827/10000000000 : ℝ)] ![(11659796145447/25000000000000 : ℝ), (9773763085143/50000000000000 : ℝ), (16906644612677/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-703394859/1250000000 : ℝ)|^65 ≤ (11659796145447/25000000000000 : ℝ)^49
        have hw : |(-703394859/1250000000 : ℝ)|=(703394859/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2921408459/10000000000 : ℝ)|^65 ≤ (9773763085143/50000000000000 : ℝ)^49
        have hw : |(2921408459/10000000000 : ℝ)|=(2921408459/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4415748827/10000000000 : ℝ)|^65 ≤ (16906644612677/50000000000000 : ℝ)^49
        have hw : |(4415748827/10000000000 : ℝ)|=(4415748827/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c301025_s0_14 (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ)) (x : Fin 3 → ℝ) :
    (1021754279/2000000000 : ℝ)*x 0 + (-567637427/2000000000 : ℝ)*x 1 + (5027182157/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1021754279/2000000000 : ℝ)^65 ≤ (1025682336217/2500000000000 : ℝ)^49 := by
    have hnat : (1021754279 : ℕ)^65*2500000000000^49 ≤ 1025682336217^49*2000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1021754279 2000000000 1025682336217 2500000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (567637427/2000000000 : ℝ)^65 ≤ (376246245199/2000000000000 : ℝ)^49 := by
    have hnat : (567637427 : ℕ)^65*2000000000000^49 ≤ 376246245199^49*2000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      567637427 2000000000 376246245199 2000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5027182157/10000000000 : ℝ)^65 ≤ (1255012321107/3125000000000 : ℝ)^49 := by
    have hnat : (5027182157 : ℕ)^65*3125000000000^49 ≤ 1255012321107^49*10000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5027182157 10000000000 1255012321107 3125000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (65/16 : ℝ)) 65 49 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1021754279/2000000000 : ℝ), (-567637427/2000000000 : ℝ), (5027182157/10000000000 : ℝ)] ![(1025682336217/2500000000000 : ℝ), (376246245199/2000000000000 : ℝ), (1255012321107/3125000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1021754279/2000000000 : ℝ)|^65 ≤ (1025682336217/2500000000000 : ℝ)^49
        have hw : |(1021754279/2000000000 : ℝ)|=(1021754279/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-567637427/2000000000 : ℝ)|^65 ≤ (376246245199/2000000000000 : ℝ)^49
        have hw : |(-567637427/2000000000 : ℝ)|=(567637427/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5027182157/10000000000 : ℝ)|^65 ≤ (1255012321107/3125000000000 : ℝ)^49
        have hw : |(5027182157/10000000000 : ℝ)|=(5027182157/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c301025_s0_15 (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ)) (x : Fin 3 → ℝ) :
    (3342864877/10000000000 : ℝ)*x 0 + (1720109937/2500000000 : ℝ)*x 1 + (-2479987001/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (3342864877/10000000000 : ℝ)^65 ≤ (4674757052881/20000000000000 : ℝ)^49 := by
    have hnat : (3342864877 : ℕ)^65*20000000000000^49 ≤ 4674757052881^49*10000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3342864877 10000000000 4674757052881 20000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1720109937/2500000000 : ℝ)^65 ≤ (12179316285527/20000000000000 : ℝ)^49 := by
    have hnat : (1720109937 : ℕ)^65*20000000000000^49 ≤ 12179316285527^49*2500000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1720109937 2500000000 12179316285527 20000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2479987001/10000000000 : ℝ)^65 ≤ (3932408321121/25000000000000 : ℝ)^49 := by
    have hnat : (2479987001 : ℕ)^65*25000000000000^49 ≤ 3932408321121^49*10000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2479987001 10000000000 3932408321121 25000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (65/16 : ℝ)) 65 49 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(3342864877/10000000000 : ℝ), (1720109937/2500000000 : ℝ), (-2479987001/10000000000 : ℝ)] ![(4674757052881/20000000000000 : ℝ), (12179316285527/20000000000000 : ℝ), (3932408321121/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(3342864877/10000000000 : ℝ)|^65 ≤ (4674757052881/20000000000000 : ℝ)^49
        have hw : |(3342864877/10000000000 : ℝ)|=(3342864877/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1720109937/2500000000 : ℝ)|^65 ≤ (12179316285527/20000000000000 : ℝ)^49
        have hw : |(1720109937/2500000000 : ℝ)|=(1720109937/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2479987001/10000000000 : ℝ)|^65 ≤ (3932408321121/25000000000000 : ℝ)^49
        have hw : |(-2479987001/10000000000 : ℝ)|=(2479987001/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c301025_s0_19 (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ)) (x : Fin 3 → ℝ) :
    (1005880699/5000000000 : ℝ)*x 0 + (2249273213/5000000000 : ℝ)*x 1 + (1246800667/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1005880699/5000000000 : ℝ)^65 ≤ (1489645339257/12500000000000 : ℝ)^49 := by
    have hnat : (1005880699 : ℕ)^65*12500000000000^49 ≤ 1489645339257^49*5000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1005880699 5000000000 1489645339257 12500000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2249273213/5000000000 : ℝ)^65 ≤ (34656895924697/100000000000000 : ℝ)^49 := by
    have hnat : (2249273213 : ℕ)^65*100000000000000^49 ≤ 34656895924697^49*5000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2249273213 5000000000 34656895924697 100000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1246800667/2000000000 : ℝ)^65 ≤ (534259413461/1000000000000 : ℝ)^49 := by
    have hnat : (1246800667 : ℕ)^65*1000000000000^49 ≤ 534259413461^49*2000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1246800667 2000000000 534259413461 1000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (65/16 : ℝ)) 65 49 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1005880699/5000000000 : ℝ), (2249273213/5000000000 : ℝ), (1246800667/2000000000 : ℝ)] ![(1489645339257/12500000000000 : ℝ), (34656895924697/100000000000000 : ℝ), (534259413461/1000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1005880699/5000000000 : ℝ)|^65 ≤ (1489645339257/12500000000000 : ℝ)^49
        have hw : |(1005880699/5000000000 : ℝ)|=(1005880699/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2249273213/5000000000 : ℝ)|^65 ≤ (34656895924697/100000000000000 : ℝ)^49
        have hw : |(2249273213/5000000000 : ℝ)|=(2249273213/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1246800667/2000000000 : ℝ)|^65 ≤ (534259413461/1000000000000 : ℝ)^49
        have hw : |(1246800667/2000000000 : ℝ)|=(1246800667/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c301025_s0_20 (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-5815645327/10000000000 : ℝ)*x 0 + (1529118929/5000000000 : ℝ)*x 1 + (2043036141/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5815645327/10000000000 : ℝ)^65 ≤ (24361382428171/50000000000000 : ℝ)^49 := by
    have hnat : (5815645327 : ℕ)^65*50000000000000^49 ≤ 24361382428171^49*10000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5815645327 10000000000 24361382428171 50000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1529118929/5000000000 : ℝ)^65 ≤ (10385606893249/50000000000000 : ℝ)^49 := by
    have hnat : (1529118929 : ℕ)^65*50000000000000^49 ≤ 10385606893249^49*5000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1529118929 5000000000 10385606893249 50000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2043036141/5000000000 : ℝ)^65 ≤ (7626505337233/25000000000000 : ℝ)^49 := by
    have hnat : (2043036141 : ℕ)^65*25000000000000^49 ≤ 7626505337233^49*5000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2043036141 5000000000 7626505337233 25000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (65/16 : ℝ)) 65 49 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-5815645327/10000000000 : ℝ), (1529118929/5000000000 : ℝ), (2043036141/5000000000 : ℝ)] ![(24361382428171/50000000000000 : ℝ), (10385606893249/50000000000000 : ℝ), (7626505337233/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-5815645327/10000000000 : ℝ)|^65 ≤ (24361382428171/50000000000000 : ℝ)^49
        have hw : |(-5815645327/10000000000 : ℝ)|=(5815645327/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1529118929/5000000000 : ℝ)|^65 ≤ (10385606893249/50000000000000 : ℝ)^49
        have hw : |(1529118929/5000000000 : ℝ)|=(1529118929/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2043036141/5000000000 : ℝ)|^65 ≤ (7626505337233/25000000000000 : ℝ)^49
        have hw : |(2043036141/5000000000 : ℝ)|=(2043036141/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c301025_s0_21 (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ)) (x : Fin 3 → ℝ) :
    (224712481/500000000 : ℝ)*x 0 + (-1538869347/5000000000 : ℝ)*x 1 + (5425942781/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (224712481/500000000 : ℝ)^65 ≤ (6922598210193/20000000000000 : ℝ)^49 := by
    have hnat : (224712481 : ℕ)^65*20000000000000^49 ≤ 6922598210193^49*500000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      224712481 500000000 6922598210193 20000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1538869347/5000000000 : ℝ)^65 ≤ (20947092130919/100000000000000 : ℝ)^49 := by
    have hnat : (1538869347 : ℕ)^65*100000000000000^49 ≤ 20947092130919^49*5000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1538869347 5000000000 20947092130919 100000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5425942781/10000000000 : ℝ)^65 ≤ (44439916806453/100000000000000 : ℝ)^49 := by
    have hnat : (5425942781 : ℕ)^65*100000000000000^49 ≤ 44439916806453^49*10000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5425942781 10000000000 44439916806453 100000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (65/16 : ℝ)) 65 49 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(224712481/500000000 : ℝ), (-1538869347/5000000000 : ℝ), (5425942781/10000000000 : ℝ)] ![(6922598210193/20000000000000 : ℝ), (20947092130919/100000000000000 : ℝ), (44439916806453/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(224712481/500000000 : ℝ)|^65 ≤ (6922598210193/20000000000000 : ℝ)^49
        have hw : |(224712481/500000000 : ℝ)|=(224712481/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1538869347/5000000000 : ℝ)|^65 ≤ (20947092130919/100000000000000 : ℝ)^49
        have hw : |(-1538869347/5000000000 : ℝ)|=(1538869347/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5425942781/10000000000 : ℝ)|^65 ≤ (44439916806453/100000000000000 : ℝ)^49
        have hw : |(5425942781/10000000000 : ℝ)|=(5425942781/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c301025_s0_22 (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ)) (x : Fin 3 → ℝ) :
    (3763255513/10000000000 : ℝ)*x 0 + (1306195763/2000000000 : ℝ)*x 1 + (-1245417791/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (3763255513/10000000000 : ℝ)^65 ≤ (27350940437947/100000000000000 : ℝ)^49 := by
    have hnat : (3763255513 : ℕ)^65*100000000000000^49 ≤ 27350940437947^49*10000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3763255513 10000000000 27350940437947 100000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1306195763/2000000000 : ℝ)^65 ≤ (14207021135213/25000000000000 : ℝ)^49 := by
    have hnat : (1306195763 : ℕ)^65*25000000000000^49 ≤ 14207021135213^49*2000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1306195763 2000000000 14207021135213 25000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1245417791/5000000000 : ℝ)^65 ≤ (7910487499871/50000000000000 : ℝ)^49 := by
    have hnat : (1245417791 : ℕ)^65*50000000000000^49 ≤ 7910487499871^49*5000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1245417791 5000000000 7910487499871 50000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (65/16 : ℝ)) 65 49 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(3763255513/10000000000 : ℝ), (1306195763/2000000000 : ℝ), (-1245417791/5000000000 : ℝ)] ![(27350940437947/100000000000000 : ℝ), (14207021135213/25000000000000 : ℝ), (7910487499871/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(3763255513/10000000000 : ℝ)|^65 ≤ (27350940437947/100000000000000 : ℝ)^49
        have hw : |(3763255513/10000000000 : ℝ)|=(3763255513/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1306195763/2000000000 : ℝ)|^65 ≤ (14207021135213/25000000000000 : ℝ)^49
        have hw : |(1306195763/2000000000 : ℝ)|=(1306195763/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1245417791/5000000000 : ℝ)|^65 ≤ (7910487499871/50000000000000 : ℝ)^49
        have hw : |(-1245417791/5000000000 : ℝ)|=(1245417791/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c301025_s0_26 (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ)) (x : Fin 3 → ℝ) :
    (25285211/125000000 : ℝ)*x 0 + (2388410617/5000000000 : ℝ)*x 1 + (5971892779/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (25285211/125000000 : ℝ)^65 ≤ (12004114870551/100000000000000 : ℝ)^49 := by
    have hnat : (25285211 : ℕ)^65*100000000000000^49 ≤ 12004114870551^49*125000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      25285211 125000000 12004114870551 100000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2388410617/5000000000 : ℝ)^65 ≤ (37529091073123/100000000000000 : ℝ)^49 := by
    have hnat : (2388410617 : ℕ)^65*100000000000000^49 ≤ 37529091073123^49*5000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2388410617 5000000000 37529091073123 100000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5971892779/10000000000 : ℝ)^65 ≤ (50466794034433/100000000000000 : ℝ)^49 := by
    have hnat : (5971892779 : ℕ)^65*100000000000000^49 ≤ 50466794034433^49*10000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5971892779 10000000000 50466794034433 100000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (65/16 : ℝ)) 65 49 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(25285211/125000000 : ℝ), (2388410617/5000000000 : ℝ), (5971892779/10000000000 : ℝ)] ![(12004114870551/100000000000000 : ℝ), (37529091073123/100000000000000 : ℝ), (50466794034433/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(25285211/125000000 : ℝ)|^65 ≤ (12004114870551/100000000000000 : ℝ)^49
        have hw : |(25285211/125000000 : ℝ)|=(25285211/125000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2388410617/5000000000 : ℝ)|^65 ≤ (37529091073123/100000000000000 : ℝ)^49
        have hw : |(2388410617/5000000000 : ℝ)|=(2388410617/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5971892779/10000000000 : ℝ)|^65 ≤ (50466794034433/100000000000000 : ℝ)^49
        have hw : |(5971892779/10000000000 : ℝ)|=(5971892779/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c301025_s1_0 (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-4892683869/10000000000 : ℝ)*x 0 + (2049256311/5000000000 : ℝ)*x 1 + (512314963/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4892683869/10000000000 : ℝ)^65 ≤ (2421334642363/6250000000000 : ℝ)^49 := by
    have hnat : (4892683869 : ℕ)^65*6250000000000^49 ≤ 2421334642363^49*10000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4892683869 10000000000 2421334642363 6250000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2049256311/5000000000 : ℝ)^65 ≤ (30629287752909/100000000000000 : ℝ)^49 := by
    have hnat : (2049256311 : ℕ)^65*100000000000000^49 ≤ 30629287752909^49*5000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2049256311 5000000000 30629287752909 100000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (512314963/1250000000 : ℝ)^65 ≤ (30629357960479/100000000000000 : ℝ)^49 := by
    have hnat : (512314963 : ℕ)^65*100000000000000^49 ≤ 30629357960479^49*1250000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      512314963 1250000000 30629357960479 100000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (65/16 : ℝ)) 65 49 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-4892683869/10000000000 : ℝ), (2049256311/5000000000 : ℝ), (512314963/1250000000 : ℝ)] ![(2421334642363/6250000000000 : ℝ), (30629287752909/100000000000000 : ℝ), (30629357960479/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-4892683869/10000000000 : ℝ)|^65 ≤ (2421334642363/6250000000000 : ℝ)^49
        have hw : |(-4892683869/10000000000 : ℝ)|=(4892683869/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2049256311/5000000000 : ℝ)|^65 ≤ (30629287752909/100000000000000 : ℝ)^49
        have hw : |(2049256311/5000000000 : ℝ)|=(2049256311/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(512314963/1250000000 : ℝ)|^65 ≤ (30629357960479/100000000000000 : ℝ)^49
        have hw : |(512314963/1250000000 : ℝ)|=(512314963/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c301025_s1_1 (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ)) (x : Fin 3 → ℝ) :
    (21204697/50000000 : ℝ)*x 0 + (-355255809/1000000000 : ℝ)*x 1 + (2628435113/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (21204697/50000000 : ℝ)^65 ≤ (16024593875667/50000000000000 : ℝ)^49 := by
    have hnat : (21204697 : ℕ)^65*50000000000000^49 ≤ 16024593875667^49*50000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      21204697 50000000 16024593875667 50000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (355255809/1000000000 : ℝ)^65 ≤ (25338396455831/100000000000000 : ℝ)^49 := by
    have hnat : (355255809 : ℕ)^65*100000000000000^49 ≤ 25338396455831^49*1000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      355255809 1000000000 25338396455831 100000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2628435113/5000000000 : ℝ)^65 ≤ (2130620788603/5000000000000 : ℝ)^49 := by
    have hnat : (2628435113 : ℕ)^65*5000000000000^49 ≤ 2130620788603^49*5000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2628435113 5000000000 2130620788603 5000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (65/16 : ℝ)) 65 49 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(21204697/50000000 : ℝ), (-355255809/1000000000 : ℝ), (2628435113/5000000000 : ℝ)] ![(16024593875667/50000000000000 : ℝ), (25338396455831/100000000000000 : ℝ), (2130620788603/5000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(21204697/50000000 : ℝ)|^65 ≤ (16024593875667/50000000000000 : ℝ)^49
        have hw : |(21204697/50000000 : ℝ)|=(21204697/50000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-355255809/1000000000 : ℝ)|^65 ≤ (25338396455831/100000000000000 : ℝ)^49
        have hw : |(-355255809/1000000000 : ℝ)|=(355255809/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2628435113/5000000000 : ℝ)|^65 ≤ (2130620788603/5000000000000 : ℝ)^49
        have hw : |(2628435113/5000000000 : ℝ)|=(2628435113/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c301025_s1_2 (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ)) (x : Fin 3 → ℝ) :
    (848186589/2000000000 : ℝ)*x 0 + (2628437801/5000000000 : ℝ)*x 1 + (-3552558821/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (848186589/2000000000 : ℝ)^65 ≤ (6409824608357/20000000000000 : ℝ)^49 := by
    have hnat : (848186589 : ℕ)^65*20000000000000^49 ≤ 6409824608357^49*2000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      848186589 2000000000 6409824608357 20000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2628437801/5000000000 : ℝ)^65 ≤ (5326559197467/12500000000000 : ℝ)^49 := by
    have hnat : (2628437801 : ℕ)^65*12500000000000^49 ≤ 5326559197467^49*5000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2628437801 5000000000 5326559197467 12500000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3552558821/10000000000 : ℝ)^65 ≤ (1583650210757/6250000000000 : ℝ)^49 := by
    have hnat : (3552558821 : ℕ)^65*6250000000000^49 ≤ 1583650210757^49*10000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3552558821 10000000000 1583650210757 6250000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (65/16 : ℝ)) 65 49 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(848186589/2000000000 : ℝ), (2628437801/5000000000 : ℝ), (-3552558821/10000000000 : ℝ)] ![(6409824608357/20000000000000 : ℝ), (5326559197467/12500000000000 : ℝ), (1583650210757/6250000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(848186589/2000000000 : ℝ)|^65 ≤ (6409824608357/20000000000000 : ℝ)^49
        have hw : |(848186589/2000000000 : ℝ)|=(848186589/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2628437801/5000000000 : ℝ)|^65 ≤ (5326559197467/12500000000000 : ℝ)^49
        have hw : |(2628437801/5000000000 : ℝ)|=(2628437801/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-3552558821/10000000000 : ℝ)|^65 ≤ (1583650210757/6250000000000 : ℝ)^49
        have hw : |(-3552558821/10000000000 : ℝ)|=(3552558821/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c301025_s1_6 (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ)) (x : Fin 3 → ℝ) :
    (752184089/2000000000 : ℝ)*x 0 + (4661873033/10000000000 : ℝ)*x 1 + (466186117/1000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (752184089/2000000000 : ℝ)^65 ≤ (27328430133869/100000000000000 : ℝ)^49 := by
    have hnat : (752184089 : ℕ)^65*100000000000000^49 ≤ 27328430133869^49*2000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      752184089 2000000000 27328430133869 100000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4661873033/10000000000 : ℝ)^65 ≤ (9083961562269/25000000000000 : ℝ)^49 := by
    have hnat : (4661873033 : ℕ)^65*25000000000000^49 ≤ 9083961562269^49*10000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4661873033 10000000000 9083961562269 25000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (466186117/1000000000 : ℝ)^65 ≤ (7267144718747/20000000000000 : ℝ)^49 := by
    have hnat : (466186117 : ℕ)^65*20000000000000^49 ≤ 7267144718747^49*1000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      466186117 1000000000 7267144718747 20000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (65/16 : ℝ)) 65 49 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(752184089/2000000000 : ℝ), (4661873033/10000000000 : ℝ), (466186117/1000000000 : ℝ)] ![(27328430133869/100000000000000 : ℝ), (9083961562269/25000000000000 : ℝ), (7267144718747/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(752184089/2000000000 : ℝ)|^65 ≤ (27328430133869/100000000000000 : ℝ)^49
        have hw : |(752184089/2000000000 : ℝ)|=(752184089/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4661873033/10000000000 : ℝ)|^65 ≤ (9083961562269/25000000000000 : ℝ)^49
        have hw : |(4661873033/10000000000 : ℝ)|=(4661873033/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(466186117/1000000000 : ℝ)|^65 ≤ (7267144718747/20000000000000 : ℝ)^49
        have hw : |(466186117/1000000000 : ℝ)|=(466186117/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_c301025 (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (36981/25000 : ℝ) (92391/50000 : ℝ) (4759/6250 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![false, true, true], ![false, false, true]]) : False := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : RawLinearData _ _ X N P T := raw_linear_data (by linarith : (1 : ℝ) ≤ p) X hX.raw
  have bounds := raw_linear_data_bounds f (by norm_num)
  have main0 : (4759/6250 : ℝ)*P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.main 0
    change (4759/6250 : ℝ)*P 0 ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order0 : 0 ≤ ((1 : ℝ)*(X 1 2+X 2 2)) ∧ ((1 : ℝ)*(X 1 2+X 2 2)) ≤ ((1 : ℝ)*(X 1 1+X 2 1)) ∧ ((1 : ℝ)*(X 1 1+X 2 1)) ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.ordered 0
    change 0 ≤ ((1 : ℝ)*pair X 0 2) ∧ ((1 : ℝ)*pair X 0 2) ≤ ((1 : ℝ)*pair X 0 1) ∧ ((1 : ℝ)*pair X 0 1) ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main1 : (4759/6250 : ℝ)*P 1 ≤ ((1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.main 1
    change (4759/6250 : ℝ)*P 1 ≤ ((1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order1 : 0 ≤ ((1 : ℝ)*(X 0 2+X 2 2)) ∧ ((1 : ℝ)*(X 0 2+X 2 2)) ≤ ((-1 : ℝ)*(X 0 0+X 2 0)) ∧ ((-1 : ℝ)*(X 0 0+X 2 0)) ≤ ((1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.ordered 1
    change 0 ≤ ((1 : ℝ)*pair X 1 2) ∧ ((1 : ℝ)*pair X 1 2) ≤ ((-1 : ℝ)*pair X 1 0) ∧ ((-1 : ℝ)*pair X 1 0) ≤ ((1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main2 : (4759/6250 : ℝ)*P 2 ≤ ((1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.main 2
    change (4759/6250 : ℝ)*P 2 ≤ ((1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order2 : 0 ≤ ((-1 : ℝ)*(X 0 1+X 1 1)) ∧ ((-1 : ℝ)*(X 0 1+X 1 1)) ≤ ((-1 : ℝ)*(X 0 0+X 1 0)) ∧ ((-1 : ℝ)*(X 0 0+X 1 0)) ≤ ((1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.ordered 2
    change 0 ≤ ((-1 : ℝ)*pair X 2 1) ∧ ((-1 : ℝ)*pair X 2 1) ≤ ((-1 : ℝ)*pair X 2 0) ∧ ((-1 : ℝ)*pair X 2 0) ≤ ((1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have base3 : ((1 : ℝ)*N 1+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 1]
  have base8 : ((-1 : ℝ)*X 0 0+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    linarith only [(f.coord 0 0).1]
  have base19 : ((1 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    linarith only [(f.coord 1 2).2]
  have base40 : ((-1 : ℝ)*X 1 1+(1 : ℝ)*X 1 2+(-1 : ℝ)*X 2 1+(1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order0.2.1]
  have base49 : ((-1 : ℝ)*X 0 2+(-1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order1.1]
  have base50 : ((1 : ℝ)*X 0 0+(1 : ℝ)*X 0 2+(1 : ℝ)*X 2 0+(1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order1.2.1]
  have base53 : ((-1 : ℝ)*N 0+(-1 : ℝ)*N 1+(1 : ℝ)*P 2) ≤ (0 : ℝ) := by
    linarith only [f.Ptriangle 2,f.sum]
  have base59 : ((1 : ℝ)*X 0 1+(1 : ℝ)*X 1 1) ≤ (0 : ℝ) := by
    linarith only [order2.1]
  have base60 : ((1 : ℝ)*X 0 0+(-1 : ℝ)*X 0 1+(1 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1) ≤ (0 : ℝ) := by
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
  have s0_pow0 : (1 : ℝ) ^ (129/32 : ℝ) ≤ (1 : ℝ) := by
    have hpowers : (1 : ℝ)^129 ≤ (1 : ℝ)^32 := by
      have hnat : (1 : ℕ)^129*1^32 ≤ 1^32*1^129 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        1 1 1 1 129 32 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (1 : ℝ)) (X := (1 : ℝ)) (by norm_num) (by norm_num) 129 32 (by norm_num) hpowers
    exact h
  have s0_corner0a : (2 : ℝ) ≤ (11876107154580011/10000000000000000 : ℝ) ^ (129/32 : ℝ) := by
    have hpowers : (2 : ℝ)^32 ≤ (11876107154580011/10000000000000000 : ℝ)^129 := by
      have hnat : (2 : ℕ)^32*10000000000000000^129 ≤ 11876107154580011^129*1^32 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2 1 11876107154580011 10000000000000000 32 129 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (11876107154580011/10000000000000000 : ℝ)) (X := (2 : ℝ)) (by norm_num) 129 32 (by norm_num) hpowers
    exact h
  have s0_corner0b : (3 : ℝ) ≤ (6566374745045327/5000000000000000 : ℝ) ^ (129/32 : ℝ) := by
    have hpowers : (3 : ℝ)^32 ≤ (6566374745045327/5000000000000000 : ℝ)^129 := by
      have hnat : (3 : ℕ)^32*5000000000000000^129 ≤ 6566374745045327^129*1^32 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        3 1 6566374745045327 5000000000000000 32 129 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (6566374745045327/5000000000000000 : ℝ)) (X := (3 : ℝ)) (by norm_num) 129 32 (by norm_num) hpowers
    exact h
  have major_s0_0 : P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0))+(1876107154580011/10000000000000000 : ℝ)*((1 : ℝ)*(X 1 1+X 2 1))+(1256642335510643/10000000000000000 : ℝ)*((1 : ℝ)*(X 1 2+X 2 2)) := by
    have hh := chart_majorant (a := (129/32 : ℝ)) (rho := (1 : ℝ)) (alpha := (1876107154580011/10000000000000000 : ℝ)) (beta := (1256642335510643/10000000000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s0_pow0,s0_corner0a]) (by linarith only [s0_pow0,s0_corner0b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![false, true, true], ![false, false, true]] hX 0 (by
        change ((1 : ℝ)*pair X 0 1) ≤ (1 : ℝ)*((1 : ℝ)*pair X 0 0)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [order0.2.2])
    change lpNorm p (pair X 0) ≤ ((1 : ℝ)*pair X 0 0)+(1876107154580011/10000000000000000 : ℝ)*((1 : ℝ)*pair X 0 1)+(1256642335510643/10000000000000000 : ℝ)*((1 : ℝ)*pair X 0 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s0_pow1 : (1 : ℝ) ^ (129/32 : ℝ) ≤ (1 : ℝ) := by
    have hpowers : (1 : ℝ)^129 ≤ (1 : ℝ)^32 := by
      have hnat : (1 : ℕ)^129*1^32 ≤ 1^32*1^129 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        1 1 1 1 129 32 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (1 : ℝ)) (X := (1 : ℝ)) (by norm_num) (by norm_num) 129 32 (by norm_num) hpowers
    exact h
  have s0_corner1a : (2 : ℝ) ≤ (11876107154580011/10000000000000000 : ℝ) ^ (129/32 : ℝ) := by
    have hpowers : (2 : ℝ)^32 ≤ (11876107154580011/10000000000000000 : ℝ)^129 := by
      have hnat : (2 : ℕ)^32*10000000000000000^129 ≤ 11876107154580011^129*1^32 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2 1 11876107154580011 10000000000000000 32 129 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (11876107154580011/10000000000000000 : ℝ)) (X := (2 : ℝ)) (by norm_num) 129 32 (by norm_num) hpowers
    exact h
  have s0_corner1b : (3 : ℝ) ≤ (6566374745045327/5000000000000000 : ℝ) ^ (129/32 : ℝ) := by
    have hpowers : (3 : ℝ)^32 ≤ (6566374745045327/5000000000000000 : ℝ)^129 := by
      have hnat : (3 : ℕ)^32*5000000000000000^129 ≤ 6566374745045327^129*1^32 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        3 1 6566374745045327 5000000000000000 32 129 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (6566374745045327/5000000000000000 : ℝ)) (X := (3 : ℝ)) (by norm_num) 129 32 (by norm_num) hpowers
    exact h
  have major_s0_1 : P 1 ≤ ((1 : ℝ)*(X 0 1+X 2 1))+(1876107154580011/10000000000000000 : ℝ)*((-1 : ℝ)*(X 0 0+X 2 0))+(1256642335510643/10000000000000000 : ℝ)*((1 : ℝ)*(X 0 2+X 2 2)) := by
    have hh := chart_majorant (a := (129/32 : ℝ)) (rho := (1 : ℝ)) (alpha := (1876107154580011/10000000000000000 : ℝ)) (beta := (1256642335510643/10000000000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s0_pow1,s0_corner1a]) (by linarith only [s0_pow1,s0_corner1b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![false, true, true], ![false, false, true]] hX 1 (by
        change ((-1 : ℝ)*pair X 1 0) ≤ (1 : ℝ)*((1 : ℝ)*pair X 1 1)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [order1.2.2])
    change lpNorm p (pair X 1) ≤ ((1 : ℝ)*pair X 1 1)+(1876107154580011/10000000000000000 : ℝ)*((-1 : ℝ)*pair X 1 0)+(1256642335510643/10000000000000000 : ℝ)*((1 : ℝ)*pair X 1 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s0_pow2 : (1 : ℝ) ^ (129/32 : ℝ) ≤ (1 : ℝ) := by
    have hpowers : (1 : ℝ)^129 ≤ (1 : ℝ)^32 := by
      have hnat : (1 : ℕ)^129*1^32 ≤ 1^32*1^129 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        1 1 1 1 129 32 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (1 : ℝ)) (X := (1 : ℝ)) (by norm_num) (by norm_num) 129 32 (by norm_num) hpowers
    exact h
  have s0_corner2a : (2 : ℝ) ≤ (11876107154580011/10000000000000000 : ℝ) ^ (129/32 : ℝ) := by
    have hpowers : (2 : ℝ)^32 ≤ (11876107154580011/10000000000000000 : ℝ)^129 := by
      have hnat : (2 : ℕ)^32*10000000000000000^129 ≤ 11876107154580011^129*1^32 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2 1 11876107154580011 10000000000000000 32 129 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (11876107154580011/10000000000000000 : ℝ)) (X := (2 : ℝ)) (by norm_num) 129 32 (by norm_num) hpowers
    exact h
  have s0_corner2b : (3 : ℝ) ≤ (6566374745045327/5000000000000000 : ℝ) ^ (129/32 : ℝ) := by
    have hpowers : (3 : ℝ)^32 ≤ (6566374745045327/5000000000000000 : ℝ)^129 := by
      have hnat : (3 : ℕ)^32*5000000000000000^129 ≤ 6566374745045327^129*1^32 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        3 1 6566374745045327 5000000000000000 32 129 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (6566374745045327/5000000000000000 : ℝ)) (X := (3 : ℝ)) (by norm_num) 129 32 (by norm_num) hpowers
    exact h
  have major_s0_2 : P 2 ≤ ((1 : ℝ)*(X 0 2+X 1 2))+(1876107154580011/10000000000000000 : ℝ)*((-1 : ℝ)*(X 0 0+X 1 0))+(1256642335510643/10000000000000000 : ℝ)*((-1 : ℝ)*(X 0 1+X 1 1)) := by
    have hh := chart_majorant (a := (129/32 : ℝ)) (rho := (1 : ℝ)) (alpha := (1876107154580011/10000000000000000 : ℝ)) (beta := (1256642335510643/10000000000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s0_pow2,s0_corner2a]) (by linarith only [s0_pow2,s0_corner2b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![false, true, true], ![false, false, true]] hX 2 (by
        change ((-1 : ℝ)*pair X 2 0) ≤ (1 : ℝ)*((1 : ℝ)*pair X 2 2)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [order2.2.2])
    change lpNorm p (pair X 2) ≤ ((1 : ℝ)*pair X 2 2)+(1876107154580011/10000000000000000 : ℝ)*((-1 : ℝ)*pair X 2 0)+(1256642335510643/10000000000000000 : ℝ)*((-1 : ℝ)*pair X 2 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have sp_s0_0 : ((-2786177891/5000000000 : ℝ)*X 0 0+(3233201591/10000000000 : ℝ)*X 0 1+(839216289/2000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c301025_s0_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_1 : ((4760452391/10000000000 : ℝ)*X 1 0+(-172632353/625000000 : ℝ)*X 1 1+(1086202411/2000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c301025_s0_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_2 : ((877219489/2500000000 : ℝ)*X 2 0+(3353020079/5000000000 : ℝ)*X 2 1+(-1268818643/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c301025_s0_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_7 : ((-1425799867/2500000000 : ℝ)*X 0 0+(1512434537/5000000000 : ℝ)*X 0 1+(66268799/156250000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c301025_s0_7 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_8 : ((4662049481/10000000000 : ℝ)*X 1 0+(-2472662823/10000000000 : ℝ)*X 1 1+(5749975347/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c301025_s0_8 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_9 : ((658106591/2000000000 : ℝ)*X 2 0+(3502368957/5000000000 : ℝ)*X 2 1+(-147665947/625000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c301025_s0_9 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_12 : ((1197731777/5000000000 : ℝ)*X 0 0+(1019870921/2000000000 : ℝ)*X 0 1+(5390063851/10000000000 : ℝ)*X 0 2+(1197731777/5000000000 : ℝ)*X 1 0+(1019870921/2000000000 : ℝ)*X 1 1+(5390063851/10000000000 : ℝ)*X 1 2+(1197731777/5000000000 : ℝ)*X 2 0+(1019870921/2000000000 : ℝ)*X 2 1+(5390063851/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c301025_s0_12 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_13 : ((-703394859/1250000000 : ℝ)*X 0 0+(2921408459/10000000000 : ℝ)*X 0 1+(4415748827/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c301025_s0_13 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_14 : ((1021754279/2000000000 : ℝ)*X 1 0+(-567637427/2000000000 : ℝ)*X 1 1+(5027182157/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c301025_s0_14 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_15 : ((3342864877/10000000000 : ℝ)*X 2 0+(1720109937/2500000000 : ℝ)*X 2 1+(-2479987001/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c301025_s0_15 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_19 : ((1005880699/5000000000 : ℝ)*X 0 0+(2249273213/5000000000 : ℝ)*X 0 1+(1246800667/2000000000 : ℝ)*X 0 2+(1005880699/5000000000 : ℝ)*X 1 0+(2249273213/5000000000 : ℝ)*X 1 1+(1246800667/2000000000 : ℝ)*X 1 2+(1005880699/5000000000 : ℝ)*X 2 0+(2249273213/5000000000 : ℝ)*X 2 1+(1246800667/2000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c301025_s0_19 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_20 : ((-5815645327/10000000000 : ℝ)*X 0 0+(1529118929/5000000000 : ℝ)*X 0 1+(2043036141/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c301025_s0_20 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_21 : ((224712481/500000000 : ℝ)*X 1 0+(-1538869347/5000000000 : ℝ)*X 1 1+(5425942781/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c301025_s0_21 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_22 : ((3763255513/10000000000 : ℝ)*X 2 0+(1306195763/2000000000 : ℝ)*X 2 1+(-1245417791/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c301025_s0_22 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_26 : ((25285211/125000000 : ℝ)*X 0 0+(2388410617/5000000000 : ℝ)*X 0 1+(5971892779/10000000000 : ℝ)*X 0 2+(25285211/125000000 : ℝ)*X 1 0+(2388410617/5000000000 : ℝ)*X 1 1+(5971892779/10000000000 : ℝ)*X 1 2+(25285211/125000000 : ℝ)*X 2 0+(2388410617/5000000000 : ℝ)*X 2 1+(5971892779/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c301025_s0_26 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have ratio_s0_0 : (0 : ℝ) ≤ ((8893/50000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(8893/50000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (3663350586643730523831/250000000000000000000000000 : ℝ) := by norm_num
    linear_combination (118160401029/50000000000 : ℝ)*(base50) + (435634885823/250000000000 : ℝ)*(base59) + (214981233301/1000000000000 : ℝ)*(base60) + (5915189600857/500000000000 : ℝ)*(major_s0_0) + (5915189600857/500000000000 : ℝ)*(major_s0_1) + (5915189600857/500000000000 : ℝ)*(major_s0_2) + (128119513/250000000000 : ℝ)*(sp_s0_0) + (27103551/1000000000000 : ℝ)*(sp_s0_1) + (15662316881247/1000000000000 : ℝ)*(sp_s0_7) + (3915780018963/250000000000 : ℝ)*(sp_s0_8) + (15663147179403/1000000000000 : ℝ)*(sp_s0_9) + (7997542662991/1000000000000 : ℝ)*(sp_s0_12) + (39727513/125000000000 : ℝ)*(sp_s0_13) + (63676557/1000000000000 : ℝ)*(sp_s0_26) + (1999401584887/250000000000 : ℝ)*(f.failure) + (15663147179403/1000000000000 : ℝ)*(f.sum) + (2587660617169427/2500000000000000000000000000 : ℝ)*base62 + (4676240235078949/5000000000000000000000000000 : ℝ)*base65 + (1247407453421051/5000000000000000000000000000 : ℝ)*base67 + (129659274169427/5000000000000000000000000000 : ℝ)*base68 + (362107973843547/625000000000000000000000000 : ℝ)*base71 + (3714220348921051/5000000000000000000000000000 : ℝ)*base73 + (234135580169427/5000000000000000000000000000 : ℝ)*base74 + (3568006443169427/5000000000000000000000000000 : ℝ)*base77 + (350927051578949/2500000000000000000000000000 : ℝ)*base78 + (6353/6250000000000000 : ℝ)*base86 + (6353/6250000000000000 : ℝ)*base88 + (6353/6250000000000000 : ℝ)*base90 + hcertificate_margin
  have ratio_s0_1 : (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(9797/100000 : ℝ)*X 0 1+(1 : ℝ)*X 2 0+(9797/100000 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (10361689674082026030519/1250000000000000000000000000 : ℝ) := by norm_num
    linear_combination (338371599491/1000000000000 : ℝ)*(base40) + (261802337251/250000000000 : ℝ)*(base50) + (1508234064217/1000000000000 : ℝ)*(base59) + (62213/20000000000 : ℝ)*(base60) + (4378095346499/500000000000 : ℝ)*(major_s0_0) + (4378095346499/500000000000 : ℝ)*(major_s0_1) + (4378095346499/500000000000 : ℝ)*(major_s0_2) + (212943537/500000000000 : ℝ)*(sp_s0_2) + (47931927/1000000000000 : ℝ)*(sp_s0_8) + (211149961/1000000000000 : ℝ)*(sp_s0_9) + (11592993875979/1000000000000 : ℝ)*(sp_s0_13) + (2898236486013/250000000000 : ℝ)*(sp_s0_14) + (11592356838943/1000000000000 : ℝ)*(sp_s0_15) + (369961546681/62500000000 : ℝ)*(sp_s0_19) + (369961546681/62500000000 : ℝ)*(f.failure) + (11592993875979/1000000000000 : ℝ)*(f.sum) + (154889905768511/2500000000000000000000000000 : ℝ)*base63 + (1862627215788857/5000000000000000000000000000 : ℝ)*base64 + (2342635209211143/5000000000000000000000000000 : ℝ)*base66 + (2673610381731489/5000000000000000000000000000 : ℝ)*base68 + (17593712569671/625000000000000000000000000 : ℝ)*base70 + (2275713809211143/5000000000000000000000000000 : ℝ)*base72 + (26270576768511/5000000000000000000000000000 : ℝ)*base75 + (556044311231489/5000000000000000000000000000 : ℝ)*base77 + (692629807961143/2500000000000000000000000000 : ℝ)*base78 + (1/1000000000000 : ℝ)*base84 + (343/781250000000000 : ℝ)*base87 + (343/781250000000000 : ℝ)*base89 + (343/781250000000000 : ℝ)*base91 + hcertificate_margin
  have ratio_s0_2 : (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(4427/100000 : ℝ)*X 0 2+(1 : ℝ)*X 1 0+(4427/100000 : ℝ)*X 1 2) := by
    have hcertificate_margin : (0 : ℝ) ≤ (140681881631611170039/12500000000000000000000000 : ℝ) := by norm_num
    linear_combination (3861551/1000000000000 : ℝ)*(base40) + (550144140461/250000000000 : ℝ)*(base50) + (454353565953/250000000000 : ℝ)*(base59) + (775305776937/62500000000 : ℝ)*(major_s0_0) + (775305776937/62500000000 : ℝ)*(major_s0_1) + (775305776937/62500000000 : ℝ)*(major_s0_2) + (13323/4000000000 : ℝ)*(sp_s0_1) + (8179931/125000000000 : ℝ)*(sp_s0_9) + (51392773/500000000000 : ℝ)*(sp_s0_12) + (64389953/1000000000000 : ℝ)*(sp_s0_14) + (4105947679019/250000000000 : ℝ)*(sp_s0_20) + (16423722995373/1000000000000 : ℝ)*(sp_s0_21) + (4105931319157/250000000000 : ℝ)*(sp_s0_22) + (209647190221/25000000000 : ℝ)*(sp_s0_26) + (8385990394387/1000000000000 : ℝ)*(f.failure) + (4105947679019/250000000000 : ℝ)*(f.sum) + (19681438993693/312500000000000000000000000 : ℝ)*base63 + (272361566065491/625000000000000000000000000 : ℝ)*base64 + (3946092434509/625000000000000000000000000 : ℝ)*base66 + (25432261818807/625000000000000000000000000 : ℝ)*base68 + (88121965186671/156250000000000000000000000 : ℝ)*base70 + (185790985565491/625000000000000000000000000 : ℝ)*base73 + (74928078006307/625000000000000000000000000 : ℝ)*base74 + (135220913868693/625000000000000000000000000 : ℝ)*base76 + (121050422002991/312500000000000000000000000 : ℝ)*base79 + (25647/25000000000000000 : ℝ)*base87 + (25647/25000000000000000 : ℝ)*base89 + (25647/25000000000000000 : ℝ)*base91 + (1/1000000000000 : ℝ)*base92 + hcertificate_margin
  have s1_pow0 : (8893/50000 : ℝ) ^ (129/32 : ℝ) ≤ (94815229025074911/100000000000000000000 : ℝ) := by
    have hpowers : (8893/50000 : ℝ)^129 ≤ (94815229025074911/100000000000000000000 : ℝ)^32 := by
      have hnat : (8893 : ℕ)^129*100000000000000000000^32 ≤ 94815229025074911^32*50000^129 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        8893 50000 94815229025074911 100000000000000000000 129 32 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (8893/50000 : ℝ)) (X := (94815229025074911/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 129 32 (by norm_num) hpowers
    exact h
  have s1_corner0a : (100094815229025074911/100000000000000000000 : ℝ) ≤ (10002351167711931/10000000000000000 : ℝ) ^ (129/32 : ℝ) := by
    have hpowers : (100094815229025074911/100000000000000000000 : ℝ)^32 ≤ (10002351167711931/10000000000000000 : ℝ)^129 := by
      have hnat : (100094815229025074911 : ℕ)^32*10000000000000000^129 ≤ 10002351167711931^129*100000000000000000000^32 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        100094815229025074911 100000000000000000000 10002351167711931 10000000000000000 32 129 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10002351167711931/10000000000000000 : ℝ)) (X := (100094815229025074911/100000000000000000000 : ℝ)) (by norm_num) 129 32 (by norm_num) hpowers
    exact h
  have s1_corner0b : (50094815229025074911/50000000000000000000 : ℝ) ≤ (5002350330669289/5000000000000000 : ℝ) ^ (129/32 : ℝ) := by
    have hpowers : (50094815229025074911/50000000000000000000 : ℝ)^32 ≤ (5002350330669289/5000000000000000 : ℝ)^129 := by
      have hnat : (50094815229025074911 : ℕ)^32*5000000000000000^129 ≤ 5002350330669289^129*50000000000000000000^32 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50094815229025074911 50000000000000000000 5002350330669289 5000000000000000 32 129 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5002350330669289/5000000000000000 : ℝ)) (X := (50094815229025074911/50000000000000000000 : ℝ)) (by norm_num) 129 32 (by norm_num) hpowers
    exact h
  have major_s1_0 : P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0))+(2351167711931/1778600000000000 : ℝ)*((1 : ℝ)*(X 1 1+X 2 1))+(2349493626647/1778600000000000 : ℝ)*((1 : ℝ)*(X 1 2+X 2 2)) := by
    have hh := chart_majorant (a := (129/32 : ℝ)) (rho := (8893/50000 : ℝ)) (alpha := (2351167711931/1778600000000000 : ℝ)) (beta := (2349493626647/1778600000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s1_pow0,s1_corner0a]) (by linarith only [s1_pow0,s1_corner0b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![false, true, true], ![false, false, true]] hX 0 (by
        change ((1 : ℝ)*pair X 0 1) ≤ (8893/50000 : ℝ)*((1 : ℝ)*pair X 0 0)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s0_0])
    change lpNorm p (pair X 0) ≤ ((1 : ℝ)*pair X 0 0)+(2351167711931/1778600000000000 : ℝ)*((1 : ℝ)*pair X 0 1)+(2349493626647/1778600000000000 : ℝ)*((1 : ℝ)*pair X 0 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s1_pow1 : (9797/100000 : ℝ) ^ (129/32 : ℝ) ≤ (2141825577126851/25000000000000000000 : ℝ) := by
    have hpowers : (9797/100000 : ℝ)^129 ≤ (2141825577126851/25000000000000000000 : ℝ)^32 := by
      have hnat : (9797 : ℕ)^129*25000000000000000000^32 ≤ 2141825577126851^32*100000^129 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        9797 100000 2141825577126851 25000000000000000000 129 32 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (9797/100000 : ℝ)) (X := (2141825577126851/25000000000000000000 : ℝ)) (by norm_num) (by norm_num) 129 32 (by norm_num) hpowers
    exact h
  have s1_corner1a : (25002141825577126851/25000000000000000000 : ℝ) ≤ (400008500615309/400000000000000 : ℝ) ^ (129/32 : ℝ) := by
    have hpowers : (25002141825577126851/25000000000000000000 : ℝ)^32 ≤ (400008500615309/400000000000000 : ℝ)^129 := by
      have hnat : (25002141825577126851 : ℕ)^32*400000000000000^129 ≤ 400008500615309^129*25000000000000000000^32 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        25002141825577126851 25000000000000000000 400008500615309 400000000000000 32 129 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (400008500615309/400000000000000 : ℝ)) (X := (25002141825577126851/25000000000000000000 : ℝ)) (by norm_num) 129 32 (by norm_num) hpowers
    exact h
  have s1_corner1b : (12502141825577126851/12500000000000000000 : ℝ) ≤ (2500106254269163/2500000000000000 : ℝ) ^ (129/32 : ℝ) := by
    have hpowers : (12502141825577126851/12500000000000000000 : ℝ)^32 ≤ (2500106254269163/2500000000000000 : ℝ)^129 := by
      have hnat : (12502141825577126851 : ℕ)^32*2500000000000000^129 ≤ 2500106254269163^129*12500000000000000000^32 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        12502141825577126851 12500000000000000000 2500106254269163 2500000000000000 32 129 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2500106254269163/2500000000000000 : ℝ)) (X := (12502141825577126851/12500000000000000000 : ℝ)) (by norm_num) 129 32 (by norm_num) hpowers
    exact h
  have major_s1_1 : P 1 ≤ ((1 : ℝ)*(X 0 1+X 2 1))+(8500615309/39188000000000 : ℝ)*((-1 : ℝ)*(X 0 0+X 2 0))+(212501693927/979700000000000 : ℝ)*((1 : ℝ)*(X 0 2+X 2 2)) := by
    have hh := chart_majorant (a := (129/32 : ℝ)) (rho := (9797/100000 : ℝ)) (alpha := (8500615309/39188000000000 : ℝ)) (beta := (212501693927/979700000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s1_pow1,s1_corner1a]) (by linarith only [s1_pow1,s1_corner1b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![false, true, true], ![false, false, true]] hX 1 (by
        change ((-1 : ℝ)*pair X 1 0) ≤ (9797/100000 : ℝ)*((1 : ℝ)*pair X 1 1)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s0_1])
    change lpNorm p (pair X 1) ≤ ((1 : ℝ)*pair X 1 1)+(8500615309/39188000000000 : ℝ)*((-1 : ℝ)*pair X 1 0)+(212501693927/979700000000000 : ℝ)*((1 : ℝ)*pair X 1 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s1_pow2 : (4427/100000 : ℝ) ^ (129/32 : ℝ) ≤ (21777550415883/6250000000000000000 : ℝ) := by
    have hpowers : (4427/100000 : ℝ)^129 ≤ (21777550415883/6250000000000000000 : ℝ)^32 := by
      have hnat : (4427 : ℕ)^129*6250000000000000000^32 ≤ 21777550415883^32*100000^129 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        4427 100000 21777550415883 6250000000000000000 129 32 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (4427/100000 : ℝ)) (X := (21777550415883/6250000000000000000 : ℝ)) (by norm_num) (by norm_num) 129 32 (by norm_num) hpowers
    exact h
  have s1_corner2a : (6250021777550415883/6250000000000000000 : ℝ) ≤ (2500002160870389/2500000000000000 : ℝ) ^ (129/32 : ℝ) := by
    have hpowers : (6250021777550415883/6250000000000000000 : ℝ)^32 ≤ (2500002160870389/2500000000000000 : ℝ)^129 := by
      have hnat : (6250021777550415883 : ℕ)^32*2500000000000000^129 ≤ 2500002160870389^129*6250000000000000000^32 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        6250021777550415883 6250000000000000000 2500002160870389 2500000000000000 32 129 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2500002160870389/2500000000000000 : ℝ)) (X := (6250021777550415883/6250000000000000000 : ℝ)) (by norm_num) 129 32 (by norm_num) hpowers
    exact h
  have s1_corner2b : (3125021777550415883/3125000000000000000 : ℝ) ≤ (625001080433779/625000000000000 : ℝ) ^ (129/32 : ℝ) := by
    have hpowers : (3125021777550415883/3125000000000000000 : ℝ)^32 ≤ (625001080433779/625000000000000 : ℝ)^129 := by
      have hnat : (3125021777550415883 : ℕ)^32*625000000000000^129 ≤ 625001080433779^129*3125000000000000000^32 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        3125021777550415883 3125000000000000000 625001080433779 625000000000000 32 129 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (625001080433779/625000000000000 : ℝ)) (X := (3125021777550415883/3125000000000000000 : ℝ)) (by norm_num) 129 32 (by norm_num) hpowers
    exact h
  have major_s1_2 : P 2 ≤ ((1 : ℝ)*(X 0 2+X 1 2))+(2160870389/110675000000000 : ℝ)*((-1 : ℝ)*(X 0 0+X 1 0))+(2160864727/110675000000000 : ℝ)*((-1 : ℝ)*(X 0 1+X 1 1)) := by
    have hh := chart_majorant (a := (129/32 : ℝ)) (rho := (4427/100000 : ℝ)) (alpha := (2160870389/110675000000000 : ℝ)) (beta := (2160864727/110675000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s1_pow2,s1_corner2a]) (by linarith only [s1_pow2,s1_corner2b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![false, true, true], ![false, false, true]] hX 2 (by
        change ((-1 : ℝ)*pair X 2 0) ≤ (4427/100000 : ℝ)*((1 : ℝ)*pair X 2 2)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s0_2])
    change lpNorm p (pair X 2) ≤ ((1 : ℝ)*pair X 2 2)+(2160870389/110675000000000 : ℝ)*((-1 : ℝ)*pair X 2 0)+(2160864727/110675000000000 : ℝ)*((-1 : ℝ)*pair X 2 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have sp_s1_0 : ((-4892683869/10000000000 : ℝ)*X 0 0+(2049256311/5000000000 : ℝ)*X 0 1+(512314963/1250000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c301025_s1_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_1 : ((21204697/50000000 : ℝ)*X 1 0+(-355255809/1000000000 : ℝ)*X 1 1+(2628435113/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c301025_s1_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_2 : ((848186589/2000000000 : ℝ)*X 2 0+(2628437801/5000000000 : ℝ)*X 2 1+(-3552558821/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c301025_s1_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_6 : ((752184089/2000000000 : ℝ)*X 0 0+(4661873033/10000000000 : ℝ)*X 0 1+(466186117/1000000000 : ℝ)*X 0 2+(752184089/2000000000 : ℝ)*X 1 0+(4661873033/10000000000 : ℝ)*X 1 1+(466186117/1000000000 : ℝ)*X 1 2+(752184089/2000000000 : ℝ)*X 2 0+(4661873033/10000000000 : ℝ)*X 2 1+(466186117/1000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c301025_s1_6 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have hsep : (-73443/12500 : ℝ) < ((-36981/25000 : ℝ)*P 0+(-36981/25000 : ℝ)*P 1+(-36981/25000 : ℝ)*P 2+(1 : ℝ)*T) := by
    have hcertificate_margin : (-73443/12500 : ℝ) < (-661123094909408670002372351751/114135050000000000000000000000 : ℝ) := by norm_num
    linear_combination (1091783/1000000000000 : ℝ)*(base3) + (599633/500000000000 : ℝ)*(base8) + (232857/500000000000 : ℝ)*(base19) + (61954350149/1000000000000 : ℝ)*(base49) + (56795840321/200000000000 : ℝ)*(base50) + (19587/250000000000 : ℝ)*(base53) + (31621568243/62500000000 : ℝ)*(base59) + (284269716621/1000000000000 : ℝ)*(base60) + (36981/25000 : ℝ)*(major_s1_0) + (36981/25000 : ℝ)*(major_s1_1) + (369809980413/250000000000 : ℝ)*(major_s1_2) + (386163968297/200000000000 : ℝ)*(sp_s1_0) + (1930821666819/1000000000000 : ℝ)*(sp_s1_1) + (965410559549/500000000000 : ℝ)*(sp_s1_2) + (999998908217/1000000000000 : ℝ)*(sp_s1_6) + (965410559549/500000000000 : ℝ)*(f.sum) + (51526137175815617/542141487500000000000000000000 : ℝ)*base63 + (103660217357193/221350000000000000000000000 : ℝ)*base64 + (9366595837101/9797000000000000000000000 : ℝ)*base66 + (39358511547469/221350000000000000000000000 : ℝ)*base69 + (850271050711681449/1968465550000000000000000000000 : ℝ)*base70 + (1554026487161/11116250000000000000000000 : ℝ)*base73 + (573966146979/3918800000000000000000000 : ℝ)*base74 + (18159783516799/88930000000000000000000000 : ℝ)*base77 + (4984249713789449/6806618828125000000000000000 : ℝ)*base78 + (1/1000000000000 : ℝ)*base81 + hcertificate_margin
  linarith only [hsep,f.failure]

end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4
theorem coarse_distinct_p001_b013 (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ))
    (c : Fin 88) (hlo : 25 ≤ c.val) (hhi : c.val < 26)
    (hn63 : c ≠ 63) (hn87 : c ≠ 87)
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (36981/25000 : ℝ) (92391/50000 : ℝ) (4759/6250 : ℝ) X (distinctOrders c) (distinctSigns c)) : False := by
  have hc : c=25 := by omega
  rcases hc with rfl
  · exact collision_c301025 p hpa (by linarith only [hpb]) X hX

end HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem solution (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ))
    (c : Fin 88) (hlo : 25 ≤ c.val) (hhi : c.val < 26)
    (hn63 : c ≠ 63) (hn87 : c ≠ 87)
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (36981/25000 : ℝ) (92391/50000 : ℝ) (4759/6250 : ℝ) X (distinctOrders c) (distinctSigns c)) : False := by
  exact HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p001_b013 p hpa hpb c hlo hhi hn63 hn87 X hX

#print axioms solution
