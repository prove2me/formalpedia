-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c304036_s1
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T16:38:55.738194+00:00
-- url     : https://prove2.me/submissions/81aeafca-0c41-4f35-95bf-00b1ea268bf7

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
theorem collision_support_c304036_s1_s1_0 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ)) (x : Fin 3 → ℝ) :
    (1154009/156250000 : ℝ)*x 0 + (-5898731459/10000000000 : ℝ)*x 1 + (-5858027331/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1154009/156250000 : ℝ)^17 ≤ (16312063913/10000000000000 : ℝ)^13 := by
    have hnat : (1154009 : ℕ)^17*10000000000000^13 ≤ 16312063913^13*156250000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1154009 156250000 16312063913 10000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5898731459/10000000000 : ℝ)^17 ≤ (501444437033/1000000000000 : ℝ)^13 := by
    have hnat : (5898731459 : ℕ)^17*1000000000000^13 ≤ 501444437033^13*10000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5898731459 10000000000 501444437033 1000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5858027331/10000000000 : ℝ)^17 ≤ (49692435640363/100000000000000 : ℝ)^13 := by
    have hnat : (5858027331 : ℕ)^17*100000000000000^13 ≤ 49692435640363^13*10000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5858027331 10000000000 49692435640363 100000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (17/4 : ℝ)) 17 13 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1154009/156250000 : ℝ), (-5898731459/10000000000 : ℝ), (-5858027331/10000000000 : ℝ)] ![(16312063913/10000000000000 : ℝ), (501444437033/1000000000000 : ℝ), (49692435640363/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1154009/156250000 : ℝ)|^17 ≤ (16312063913/10000000000000 : ℝ)^13
        have hw : |(1154009/156250000 : ℝ)|=(1154009/156250000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-5898731459/10000000000 : ℝ)|^17 ≤ (501444437033/1000000000000 : ℝ)^13
        have hw : |(-5898731459/10000000000 : ℝ)|=(5898731459/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-5858027331/10000000000 : ℝ)|^17 ≤ (49692435640363/100000000000000 : ℝ)^13
        have hw : |(-5858027331/10000000000 : ℝ)|=(5858027331/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304036_s1_s1_1 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ)) (x : Fin 3 → ℝ) :
    (6124554227/10000000000 : ℝ)*x 0 + (3308424653/10000000000 : ℝ)*x 1 + (-1667623781/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (6124554227/10000000000 : ℝ)^17 ≤ (26334734561343/50000000000000 : ℝ)^13 := by
    have hnat : (6124554227 : ℕ)^17*50000000000000^13 ≤ 26334734561343^13*10000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6124554227 10000000000 26334734561343 50000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3308424653/10000000000 : ℝ)^17 ≤ (23540322139341/100000000000000 : ℝ)^13 := by
    have hnat : (3308424653 : ℕ)^17*100000000000000^13 ≤ 23540322139341^13*10000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3308424653 10000000000 23540322139341 100000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1667623781/5000000000 : ℝ)^17 ≤ (2379020872797/10000000000000 : ℝ)^13 := by
    have hnat : (1667623781 : ℕ)^17*10000000000000^13 ≤ 2379020872797^13*5000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1667623781 5000000000 2379020872797 10000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (17/4 : ℝ)) 17 13 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(6124554227/10000000000 : ℝ), (3308424653/10000000000 : ℝ), (-1667623781/5000000000 : ℝ)] ![(26334734561343/50000000000000 : ℝ), (23540322139341/100000000000000 : ℝ), (2379020872797/10000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(6124554227/10000000000 : ℝ)|^17 ≤ (26334734561343/50000000000000 : ℝ)^13
        have hw : |(6124554227/10000000000 : ℝ)|=(6124554227/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3308424653/10000000000 : ℝ)|^17 ≤ (23540322139341/100000000000000 : ℝ)^13
        have hw : |(3308424653/10000000000 : ℝ)|=(3308424653/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1667623781/5000000000 : ℝ)|^17 ≤ (2379020872797/10000000000000 : ℝ)^13
        have hw : |(-1667623781/5000000000 : ℝ)|=(1667623781/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304036_s1_s1_2 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ)) (x : Fin 3 → ℝ) :
    (6055235493/10000000000 : ℝ)*x 0 + (-1674970583/5000000000 : ℝ)*x 1 + (3377100667/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (6055235493/10000000000 : ℝ)^17 ≤ (6486410755559/12500000000000 : ℝ)^13 := by
    have hnat : (6055235493 : ℕ)^17*12500000000000^13 ≤ 6486410755559^13*10000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6055235493 10000000000 6486410755559 12500000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1674970583/5000000000 : ℝ)^17 ≤ (2990919928711/12500000000000 : ℝ)^13 := by
    have hnat : (1674970583 : ℕ)^17*12500000000000^13 ≤ 2990919928711^13*5000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1674970583 5000000000 2990919928711 12500000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3377100667/10000000000 : ℝ)^17 ≤ (1511334656659/6250000000000 : ℝ)^13 := by
    have hnat : (3377100667 : ℕ)^17*6250000000000^13 ≤ 1511334656659^13*10000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3377100667 10000000000 1511334656659 6250000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (17/4 : ℝ)) 17 13 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(6055235493/10000000000 : ℝ), (-1674970583/5000000000 : ℝ), (3377100667/10000000000 : ℝ)] ![(6486410755559/12500000000000 : ℝ), (2990919928711/12500000000000 : ℝ), (1511334656659/6250000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(6055235493/10000000000 : ℝ)|^17 ≤ (6486410755559/12500000000000 : ℝ)^13
        have hw : |(6055235493/10000000000 : ℝ)|=(6055235493/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1674970583/5000000000 : ℝ)|^17 ≤ (2990919928711/12500000000000 : ℝ)^13
        have hw : |(-1674970583/5000000000 : ℝ)|=(1674970583/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(3377100667/10000000000 : ℝ)|^17 ≤ (1511334656659/6250000000000 : ℝ)^13
        have hw : |(3377100667/10000000000 : ℝ)|=(3377100667/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304036_s1_s1_3 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ)) (x : Fin 3 → ℝ) :
    (1 : ℝ)*x 0 + (0 : ℝ)*x 1 + (0 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1 : ℝ)^17 ≤ (1 : ℝ)^13 := by
    have hnat : (1 : ℕ)^17*1^13 ≤ 1^13*1^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1 1 1 1 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (0 : ℝ)^17 ≤ (0 : ℝ)^13 := by
    have hnat : (0 : ℕ)^17*1^13 ≤ 0^13*1^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      0 1 0 1 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (0 : ℝ)^17 ≤ (0 : ℝ)^13 := by
    have hnat : (0 : ℕ)^17*1^13 ≤ 0^13*1^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      0 1 0 1 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (17/4 : ℝ)) 17 13 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1 : ℝ), (0 : ℝ), (0 : ℝ)] ![(1 : ℝ), (0 : ℝ), (0 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1 : ℝ)|^17 ≤ (1 : ℝ)^13
        have hw : |(1 : ℝ)|=(1 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(0 : ℝ)|^17 ≤ (0 : ℝ)^13
        have hw : |(0 : ℝ)|=(0 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(0 : ℝ)|^17 ≤ (0 : ℝ)^13
        have hw : |(0 : ℝ)|=(0 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304036_s1_s1_6 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ)) (x : Fin 3 → ℝ) :
    (4944843301/10000000000 : ℝ)*x 0 + (-4005666041/10000000000 : ℝ)*x 1 + (-994506247/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4944843301/10000000000 : ℝ)^17 ≤ (4976862403979/12500000000000 : ℝ)^13 := by
    have hnat : (4944843301 : ℕ)^17*12500000000000^13 ≤ 4976862403979^13*10000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4944843301 10000000000 4976862403979 12500000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4005666041/10000000000 : ℝ)^17 ≤ (6045758674901/20000000000000 : ℝ)^13 := by
    have hnat : (4005666041 : ℕ)^17*20000000000000^13 ≤ 6045758674901^13*10000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4005666041 10000000000 6045758674901 20000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (994506247/2500000000 : ℝ)^17 ≤ (14978153688023/50000000000000 : ℝ)^13 := by
    have hnat : (994506247 : ℕ)^17*50000000000000^13 ≤ 14978153688023^13*2500000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      994506247 2500000000 14978153688023 50000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (17/4 : ℝ)) 17 13 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4944843301/10000000000 : ℝ), (-4005666041/10000000000 : ℝ), (-994506247/2500000000 : ℝ)] ![(4976862403979/12500000000000 : ℝ), (6045758674901/20000000000000 : ℝ), (14978153688023/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4944843301/10000000000 : ℝ)|^17 ≤ (4976862403979/12500000000000 : ℝ)^13
        have hw : |(4944843301/10000000000 : ℝ)|=(4944843301/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-4005666041/10000000000 : ℝ)|^17 ≤ (6045758674901/20000000000000 : ℝ)^13
        have hw : |(-4005666041/10000000000 : ℝ)|=(4005666041/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-994506247/2500000000 : ℝ)|^17 ≤ (14978153688023/50000000000000 : ℝ)^13
        have hw : |(-994506247/2500000000 : ℝ)|=(994506247/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304036_s1_s1_7 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ)) (x : Fin 3 → ℝ) :
    (26401611/1000000000 : ℝ)*x 0 + (-1692697381/2500000000 : ℝ)*x 1 + (-975073321/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (26401611/1000000000 : ℝ)^17 ≤ (862935333527/100000000000000 : ℝ)^13 := by
    have hnat : (26401611 : ℕ)^17*100000000000000^13 ≤ 862935333527^13*1000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      26401611 1000000000 862935333527 100000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1692697381/2500000000 : ℝ)^17 ≤ (15013029632787/25000000000000 : ℝ)^13 := by
    have hnat : (1692697381 : ℕ)^17*25000000000000^13 ≤ 15013029632787^13*2500000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1692697381 2500000000 15013029632787 25000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (975073321/2000000000 : ℝ)^17 ≤ (39084946123537/100000000000000 : ℝ)^13 := by
    have hnat : (975073321 : ℕ)^17*100000000000000^13 ≤ 39084946123537^13*2000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      975073321 2000000000 39084946123537 100000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (17/4 : ℝ)) 17 13 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(26401611/1000000000 : ℝ), (-1692697381/2500000000 : ℝ), (-975073321/2000000000 : ℝ)] ![(862935333527/100000000000000 : ℝ), (15013029632787/25000000000000 : ℝ), (39084946123537/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(26401611/1000000000 : ℝ)|^17 ≤ (862935333527/100000000000000 : ℝ)^13
        have hw : |(26401611/1000000000 : ℝ)|=(26401611/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1692697381/2500000000 : ℝ)|^17 ≤ (15013029632787/25000000000000 : ℝ)^13
        have hw : |(-1692697381/2500000000 : ℝ)|=(1692697381/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-975073321/2000000000 : ℝ)|^17 ≤ (39084946123537/100000000000000 : ℝ)^13
        have hw : |(-975073321/2000000000 : ℝ)|=(975073321/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304036_s1_s1_8 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ)) (x : Fin 3 → ℝ) :
    (4510266171/10000000000 : ℝ)*x 0 + (5763362311/10000000000 : ℝ)*x 1 + (-3085953/12500000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4510266171/10000000000 : ℝ)^17 ≤ (35302286947107/100000000000000 : ℝ)^13 := by
    have hnat : (4510266171 : ℕ)^17*100000000000000^13 ≤ 35302286947107^13*10000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4510266171 10000000000 35302286947107 100000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5763362311/10000000000 : ℝ)^17 ≤ (24322474048907/50000000000000 : ℝ)^13 := by
    have hnat : (5763362311 : ℕ)^17*50000000000000^13 ≤ 24322474048907^13*10000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5763362311 10000000000 24322474048907 50000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3085953/12500000 : ℝ)^17 ≤ (16052764941907/100000000000000 : ℝ)^13 := by
    have hnat : (3085953 : ℕ)^17*100000000000000^13 ≤ 16052764941907^13*12500000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3085953 12500000 16052764941907 100000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (17/4 : ℝ)) 17 13 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4510266171/10000000000 : ℝ), (5763362311/10000000000 : ℝ), (-3085953/12500000 : ℝ)] ![(35302286947107/100000000000000 : ℝ), (24322474048907/50000000000000 : ℝ), (16052764941907/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4510266171/10000000000 : ℝ)|^17 ≤ (35302286947107/100000000000000 : ℝ)^13
        have hw : |(4510266171/10000000000 : ℝ)|=(4510266171/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5763362311/10000000000 : ℝ)|^17 ≤ (24322474048907/50000000000000 : ℝ)^13
        have hw : |(5763362311/10000000000 : ℝ)|=(5763362311/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-3085953/12500000 : ℝ)|^17 ≤ (16052764941907/100000000000000 : ℝ)^13
        have hw : |(-3085953/12500000 : ℝ)|=(3085953/12500000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304036_s1_s1_9 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ)) (x : Fin 3 → ℝ) :
    (2781350327/5000000000 : ℝ)*x 0 + (-294205689/2500000000 : ℝ)*x 1 + (5656209179/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2781350327/5000000000 : ℝ)^17 ≤ (46442122103447/100000000000000 : ℝ)^13 := by
    have hnat : (2781350327 : ℕ)^17*100000000000000^13 ≤ 46442122103447^13*5000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2781350327 5000000000 46442122103447 100000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (294205689/2500000000 : ℝ)^17 ≤ (6092225898211/100000000000000 : ℝ)^13 := by
    have hnat : (294205689 : ℕ)^17*100000000000000^13 ≤ 6092225898211^13*2500000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      294205689 2500000000 6092225898211 100000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5656209179/10000000000 : ℝ)^17 ≤ (23732825989227/50000000000000 : ℝ)^13 := by
    have hnat : (5656209179 : ℕ)^17*50000000000000^13 ≤ 23732825989227^13*10000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5656209179 10000000000 23732825989227 50000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (17/4 : ℝ)) 17 13 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2781350327/5000000000 : ℝ), (-294205689/2500000000 : ℝ), (5656209179/10000000000 : ℝ)] ![(46442122103447/100000000000000 : ℝ), (6092225898211/100000000000000 : ℝ), (23732825989227/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2781350327/5000000000 : ℝ)|^17 ≤ (46442122103447/100000000000000 : ℝ)^13
        have hw : |(2781350327/5000000000 : ℝ)|=(2781350327/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-294205689/2500000000 : ℝ)|^17 ≤ (6092225898211/100000000000000 : ℝ)^13
        have hw : |(-294205689/2500000000 : ℝ)|=(294205689/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5656209179/10000000000 : ℝ)|^17 ≤ (23732825989227/50000000000000 : ℝ)^13
        have hw : |(5656209179/10000000000 : ℝ)|=(5656209179/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304036_s1_s1_13 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ)) (x : Fin 3 → ℝ) :
    (1062531391/2000000000 : ℝ)*x 0 + (-1581547407/5000000000 : ℝ)*x 1 + (-4389506723/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1062531391/2000000000 : ℝ)^17 ≤ (43731293139653/100000000000000 : ℝ)^13 := by
    have hnat : (1062531391 : ℕ)^17*100000000000000^13 ≤ 43731293139653^13*2000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1062531391 2000000000 43731293139653 100000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1581547407/5000000000 : ℝ)^17 ≤ (5549330504999/25000000000000 : ℝ)^13 := by
    have hnat : (1581547407 : ℕ)^17*25000000000000^13 ≤ 5549330504999^13*5000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1581547407 5000000000 5549330504999 25000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4389506723/10000000000 : ℝ)^17 ≤ (34071384827067/100000000000000 : ℝ)^13 := by
    have hnat : (4389506723 : ℕ)^17*100000000000000^13 ≤ 34071384827067^13*10000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4389506723 10000000000 34071384827067 100000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (17/4 : ℝ)) 17 13 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1062531391/2000000000 : ℝ), (-1581547407/5000000000 : ℝ), (-4389506723/10000000000 : ℝ)] ![(43731293139653/100000000000000 : ℝ), (5549330504999/25000000000000 : ℝ), (34071384827067/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1062531391/2000000000 : ℝ)|^17 ≤ (43731293139653/100000000000000 : ℝ)^13
        have hw : |(1062531391/2000000000 : ℝ)|=(1062531391/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1581547407/5000000000 : ℝ)|^17 ≤ (5549330504999/25000000000000 : ℝ)^13
        have hw : |(-1581547407/5000000000 : ℝ)|=(1581547407/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-4389506723/10000000000 : ℝ)|^17 ≤ (34071384827067/100000000000000 : ℝ)^13
        have hw : |(-4389506723/10000000000 : ℝ)|=(4389506723/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304036_s1_s1_14 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ)) (x : Fin 3 → ℝ) :
    (74852113/5000000000 : ℝ)*x 0 + (-1164064159/2500000000 : ℝ)*x 1 + (-1401037803/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (74852113/5000000000 : ℝ)^17 ≤ (410929781481/100000000000000 : ℝ)^13 := by
    have hnat : (74852113 : ℕ)^17*100000000000000^13 ≤ 410929781481^13*5000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      74852113 5000000000 410929781481 100000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1164064159/2500000000 : ℝ)^17 ≤ (36803948940221/100000000000000 : ℝ)^13 := by
    have hnat : (1164064159 : ℕ)^17*100000000000000^13 ≤ 36803948940221^13*2500000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1164064159 2500000000 36803948940221 100000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1401037803/2000000000 : ℝ)^17 ≤ (62785121258323/100000000000000 : ℝ)^13 := by
    have hnat : (1401037803 : ℕ)^17*100000000000000^13 ≤ 62785121258323^13*2000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1401037803 2000000000 62785121258323 100000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (17/4 : ℝ)) 17 13 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(74852113/5000000000 : ℝ), (-1164064159/2500000000 : ℝ), (-1401037803/2000000000 : ℝ)] ![(410929781481/100000000000000 : ℝ), (36803948940221/100000000000000 : ℝ), (62785121258323/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(74852113/5000000000 : ℝ)|^17 ≤ (410929781481/100000000000000 : ℝ)^13
        have hw : |(74852113/5000000000 : ℝ)|=(74852113/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1164064159/2500000000 : ℝ)|^17 ≤ (36803948940221/100000000000000 : ℝ)^13
        have hw : |(-1164064159/2500000000 : ℝ)|=(1164064159/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1401037803/2000000000 : ℝ)|^17 ≤ (62785121258323/100000000000000 : ℝ)^13
        have hw : |(-1401037803/2000000000 : ℝ)|=(1401037803/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304036_s1_s1_15 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ)) (x : Fin 3 → ℝ) :
    (3482744587/10000000000 : ℝ)*x 0 + (136423661/400000000 : ℝ)*x 1 + (-1478837993/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (3482744587/10000000000 : ℝ)^17 ≤ (25175287210433/100000000000000 : ℝ)^13 := by
    have hnat : (3482744587 : ℕ)^17*100000000000000^13 ≤ 25175287210433^13*10000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3482744587 10000000000 25175287210433 100000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (136423661/400000000 : ℝ)^17 ≤ (3061928297971/12500000000000 : ℝ)^13 := by
    have hnat : (136423661 : ℕ)^17*12500000000000^13 ≤ 3061928297971^13*400000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      136423661 400000000 3061928297971 12500000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1478837993/2500000000 : ℝ)^17 ≤ (50329286394199/100000000000000 : ℝ)^13 := by
    have hnat : (1478837993 : ℕ)^17*100000000000000^13 ≤ 50329286394199^13*2500000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1478837993 2500000000 50329286394199 100000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (17/4 : ℝ)) 17 13 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(3482744587/10000000000 : ℝ), (136423661/400000000 : ℝ), (-1478837993/2500000000 : ℝ)] ![(25175287210433/100000000000000 : ℝ), (3061928297971/12500000000000 : ℝ), (50329286394199/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(3482744587/10000000000 : ℝ)|^17 ≤ (25175287210433/100000000000000 : ℝ)^13
        have hw : |(3482744587/10000000000 : ℝ)|=(3482744587/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(136423661/400000000 : ℝ)|^17 ≤ (3061928297971/12500000000000 : ℝ)^13
        have hw : |(136423661/400000000 : ℝ)|=(136423661/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1478837993/2500000000 : ℝ)|^17 ≤ (50329286394199/100000000000000 : ℝ)^13
        have hw : |(-1478837993/2500000000 : ℝ)|=(1478837993/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304036_s1_s1_16 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ)) (x : Fin 3 → ℝ) :
    (1622307917/2000000000 : ℝ)*x 0 + (-178370243/1250000000 : ℝ)*x 1 + (2474932013/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1622307917/2000000000 : ℝ)^17 ≤ (9507034875113/12500000000000 : ℝ)^13 := by
    have hnat : (1622307917 : ℕ)^17*12500000000000^13 ≤ 9507034875113^13*2000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1622307917 2000000000 9507034875113 12500000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (178370243/1250000000 : ℝ)^17 ≤ (7838475192011/100000000000000 : ℝ)^13 := by
    have hnat : (178370243 : ℕ)^17*100000000000000^13 ≤ 7838475192011^13*1250000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      178370243 1250000000 7838475192011 100000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2474932013/10000000000 : ℝ)^17 ≤ (1006577862219/6250000000000 : ℝ)^13 := by
    have hnat : (2474932013 : ℕ)^17*6250000000000^13 ≤ 1006577862219^13*10000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2474932013 10000000000 1006577862219 6250000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (17/4 : ℝ)) 17 13 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1622307917/2000000000 : ℝ), (-178370243/1250000000 : ℝ), (2474932013/10000000000 : ℝ)] ![(9507034875113/12500000000000 : ℝ), (7838475192011/100000000000000 : ℝ), (1006577862219/6250000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1622307917/2000000000 : ℝ)|^17 ≤ (9507034875113/12500000000000 : ℝ)^13
        have hw : |(1622307917/2000000000 : ℝ)|=(1622307917/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-178370243/1250000000 : ℝ)|^17 ≤ (7838475192011/100000000000000 : ℝ)^13
        have hw : |(-178370243/1250000000 : ℝ)|=(178370243/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2474932013/10000000000 : ℝ)|^17 ≤ (1006577862219/6250000000000 : ℝ)^13
        have hw : |(2474932013/10000000000 : ℝ)|=(2474932013/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304036_s1_s1_19 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ)) (x : Fin 3 → ℝ) :
    (7103069801/10000000000 : ℝ)*x 0 + (-1070723851/5000000000 : ℝ)*x 1 + (-3221739499/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (7103069801/10000000000 : ℝ)^17 ≤ (15983695354773/25000000000000 : ℝ)^13 := by
    have hnat : (7103069801 : ℕ)^17*25000000000000^13 ≤ 15983695354773^13*10000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      7103069801 10000000000 15983695354773 25000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1070723851/5000000000 : ℝ)^17 ≤ (13328194147523/100000000000000 : ℝ)^13 := by
    have hnat : (1070723851 : ℕ)^17*100000000000000^13 ≤ 13328194147523^13*5000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1070723851 5000000000 13328194147523 100000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3221739499/10000000000 : ℝ)^17 ≤ (22737024424103/100000000000000 : ℝ)^13 := by
    have hnat : (3221739499 : ℕ)^17*100000000000000^13 ≤ 22737024424103^13*10000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3221739499 10000000000 22737024424103 100000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (17/4 : ℝ)) 17 13 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(7103069801/10000000000 : ℝ), (-1070723851/5000000000 : ℝ), (-3221739499/10000000000 : ℝ)] ![(15983695354773/25000000000000 : ℝ), (13328194147523/100000000000000 : ℝ), (22737024424103/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(7103069801/10000000000 : ℝ)|^17 ≤ (15983695354773/25000000000000 : ℝ)^13
        have hw : |(7103069801/10000000000 : ℝ)|=(7103069801/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1070723851/5000000000 : ℝ)|^17 ≤ (13328194147523/100000000000000 : ℝ)^13
        have hw : |(-1070723851/5000000000 : ℝ)|=(1070723851/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-3221739499/10000000000 : ℝ)|^17 ≤ (22737024424103/100000000000000 : ℝ)^13
        have hw : |(-3221739499/10000000000 : ℝ)|=(3221739499/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304036_s1_s1_20 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ)) (x : Fin 3 → ℝ) :
    (164597261/10000000000 : ℝ)*x 0 + (-3539410113/5000000000 : ℝ)*x 1 + (-1141779377/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (164597261/10000000000 : ℝ)^17 ≤ (232594565537/50000000000000 : ℝ)^13 := by
    have hnat : (164597261 : ℕ)^17*50000000000000^13 ≤ 232594565537^13*10000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      164597261 10000000000 232594565537 50000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3539410113/5000000000 : ℝ)^17 ≤ (63649500673451/100000000000000 : ℝ)^13 := by
    have hnat : (3539410113 : ℕ)^17*100000000000000^13 ≤ 63649500673451^13*5000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3539410113 5000000000 63649500673451 100000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1141779377/2500000000 : ℝ)^17 ≤ (35885310180003/100000000000000 : ℝ)^13 := by
    have hnat : (1141779377 : ℕ)^17*100000000000000^13 ≤ 35885310180003^13*2500000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1141779377 2500000000 35885310180003 100000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (17/4 : ℝ)) 17 13 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(164597261/10000000000 : ℝ), (-3539410113/5000000000 : ℝ), (-1141779377/2500000000 : ℝ)] ![(232594565537/50000000000000 : ℝ), (63649500673451/100000000000000 : ℝ), (35885310180003/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(164597261/10000000000 : ℝ)|^17 ≤ (232594565537/50000000000000 : ℝ)^13
        have hw : |(164597261/10000000000 : ℝ)|=(164597261/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-3539410113/5000000000 : ℝ)|^17 ≤ (63649500673451/100000000000000 : ℝ)^13
        have hw : |(-3539410113/5000000000 : ℝ)|=(3539410113/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1141779377/2500000000 : ℝ)|^17 ≤ (35885310180003/100000000000000 : ℝ)^13
        have hw : |(-1141779377/2500000000 : ℝ)|=(1141779377/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304036_s1_s1_21 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ)) (x : Fin 3 → ℝ) :
    (4042684953/5000000000 : ℝ)*x 0 + (2647613729/10000000000 : ℝ)*x 1 + (-1261861421/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4042684953/5000000000 : ℝ)^17 ≤ (7573556348327/10000000000000 : ℝ)^13 := by
    have hnat : (4042684953 : ℕ)^17*10000000000000^13 ≤ 7573556348327^13*5000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4042684953 5000000000 7573556348327 10000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2647613729/10000000000 : ℝ)^17 ≤ (17590226510739/100000000000000 : ℝ)^13 := by
    have hnat : (2647613729 : ℕ)^17*100000000000000^13 ≤ 17590226510739^13*10000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2647613729 10000000000 17590226510739 100000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1261861421/10000000000 : ℝ)^17 ≤ (83427624891/1250000000000 : ℝ)^13 := by
    have hnat : (1261861421 : ℕ)^17*1250000000000^13 ≤ 83427624891^13*10000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1261861421 10000000000 83427624891 1250000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (17/4 : ℝ)) 17 13 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4042684953/5000000000 : ℝ), (2647613729/10000000000 : ℝ), (-1261861421/10000000000 : ℝ)] ![(7573556348327/10000000000000 : ℝ), (17590226510739/100000000000000 : ℝ), (83427624891/1250000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4042684953/5000000000 : ℝ)|^17 ≤ (7573556348327/10000000000000 : ℝ)^13
        have hw : |(4042684953/5000000000 : ℝ)|=(4042684953/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2647613729/10000000000 : ℝ)|^17 ≤ (17590226510739/100000000000000 : ℝ)^13
        have hw : |(2647613729/10000000000 : ℝ)|=(2647613729/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1261861421/10000000000 : ℝ)|^17 ≤ (83427624891/1250000000000 : ℝ)^13
        have hw : |(-1261861421/10000000000 : ℝ)|=(1261861421/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304036_s1_s1_22 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ)) (x : Fin 3 → ℝ) :
    (903473531/2500000000 : ℝ)*x 0 + (-692207613/1250000000 : ℝ)*x 1 + (464582469/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (903473531/2500000000 : ℝ)^17 ≤ (13211066166349/50000000000000 : ℝ)^13 := by
    have hnat : (903473531 : ℕ)^17*50000000000000^13 ≤ 13211066166349^13*2500000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      903473531 2500000000 13211066166349 50000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (692207613/1250000000 : ℝ)^17 ≤ (46168934650137/100000000000000 : ℝ)^13 := by
    have hnat : (692207613 : ℕ)^17*100000000000000^13 ≤ 46168934650137^13*1250000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      692207613 1250000000 46168934650137 100000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (464582469/1250000000 : ℝ)^17 ≤ (1370446649819/5000000000000 : ℝ)^13 := by
    have hnat : (464582469 : ℕ)^17*5000000000000^13 ≤ 1370446649819^13*1250000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      464582469 1250000000 1370446649819 5000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (17/4 : ℝ)) 17 13 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(903473531/2500000000 : ℝ), (-692207613/1250000000 : ℝ), (464582469/1250000000 : ℝ)] ![(13211066166349/50000000000000 : ℝ), (46168934650137/100000000000000 : ℝ), (1370446649819/5000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(903473531/2500000000 : ℝ)|^17 ≤ (13211066166349/50000000000000 : ℝ)^13
        have hw : |(903473531/2500000000 : ℝ)|=(903473531/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-692207613/1250000000 : ℝ)|^17 ≤ (46168934650137/100000000000000 : ℝ)^13
        have hw : |(-692207613/1250000000 : ℝ)|=(692207613/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(464582469/1250000000 : ℝ)|^17 ≤ (1370446649819/5000000000000 : ℝ)^13
        have hw : |(464582469/1250000000 : ℝ)|=(464582469/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304036_s1_s1_26 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ)) (x : Fin 3 → ℝ) :
    (3504158161/5000000000 : ℝ)*x 0 + (-197710701/625000000 : ℝ)*x 1 + (-468276933/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (3504158161/5000000000 : ℝ)^17 ≤ (31410888532827/50000000000000 : ℝ)^13 := by
    have hnat : (3504158161 : ℕ)^17*50000000000000^13 ≤ 31410888532827^13*5000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3504158161 5000000000 31410888532827 50000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (197710701/625000000 : ℝ)^17 ≤ (2219985855559/10000000000000 : ℝ)^13 := by
    have hnat : (197710701 : ℕ)^17*10000000000000^13 ≤ 2219985855559^13*625000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      197710701 625000000 2219985855559 10000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (468276933/2000000000 : ℝ)^17 ≤ (748918218159/5000000000000 : ℝ)^13 := by
    have hnat : (468276933 : ℕ)^17*5000000000000^13 ≤ 748918218159^13*2000000000^17 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      468276933 2000000000 748918218159 5000000000000 17 13 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (17/4 : ℝ)) 17 13 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(3504158161/5000000000 : ℝ), (-197710701/625000000 : ℝ), (-468276933/2000000000 : ℝ)] ![(31410888532827/50000000000000 : ℝ), (2219985855559/10000000000000 : ℝ), (748918218159/5000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(3504158161/5000000000 : ℝ)|^17 ≤ (31410888532827/50000000000000 : ℝ)^13
        have hw : |(3504158161/5000000000 : ℝ)|=(3504158161/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-197710701/625000000 : ℝ)|^17 ≤ (2219985855559/10000000000000 : ℝ)^13
        have hw : |(-197710701/625000000 : ℝ)|=(197710701/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-468276933/2000000000 : ℝ)|^17 ≤ (748918218159/5000000000000 : ℝ)^13
        have hw : |(-468276933/2000000000 : ℝ)|=(468276933/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_c304036_s1 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (18959/12500 : ℝ) (187821/100000 : ℝ) (76617/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, false, false], ![true, false, false]])
    (hprev0 : (0 : ℝ) ≤ ((16411/25000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(16411/25000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-22041/25000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(-22041/25000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-45559/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-45559/50000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((15491/50000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(15491/50000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-73921/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(-73921/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-74611/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-74611/100000 : ℝ)*X 1 2) := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : RawLinearData _ _ X N P T := raw_linear_data (by linarith : (1 : ℝ) ≤ p) X hX.raw
  have bounds := raw_linear_data_bounds f (by norm_num)
  have main0 : (76617/100000 : ℝ)*P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.main 0
    change (76617/100000 : ℝ)*P 0 ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order0 : 0 ≤ ((1 : ℝ)*(X 1 2+X 2 2)) ∧ ((1 : ℝ)*(X 1 2+X 2 2)) ≤ ((1 : ℝ)*(X 1 1+X 2 1)) ∧ ((1 : ℝ)*(X 1 1+X 2 1)) ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.ordered 0
    change 0 ≤ ((1 : ℝ)*pair X 0 2) ∧ ((1 : ℝ)*pair X 0 2) ≤ ((1 : ℝ)*pair X 0 1) ∧ ((1 : ℝ)*pair X 0 1) ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main1 : (76617/100000 : ℝ)*P 1 ≤ ((-1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.main 1
    change (76617/100000 : ℝ)*P 1 ≤ ((-1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order1 : 0 ≤ ((-1 : ℝ)*(X 0 2+X 2 2)) ∧ ((-1 : ℝ)*(X 0 2+X 2 2)) ≤ ((1 : ℝ)*(X 0 0+X 2 0)) ∧ ((1 : ℝ)*(X 0 0+X 2 0)) ≤ ((-1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.ordered 1
    change 0 ≤ ((-1 : ℝ)*pair X 1 2) ∧ ((-1 : ℝ)*pair X 1 2) ≤ ((1 : ℝ)*pair X 1 0) ∧ ((1 : ℝ)*pair X 1 0) ≤ ((-1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main2 : (76617/100000 : ℝ)*P 2 ≤ ((-1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.main 2
    change (76617/100000 : ℝ)*P 2 ≤ ((-1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order2 : 0 ≤ ((-1 : ℝ)*(X 0 1+X 1 1)) ∧ ((-1 : ℝ)*(X 0 1+X 1 1)) ≤ ((1 : ℝ)*(X 0 0+X 1 0)) ∧ ((1 : ℝ)*(X 0 0+X 1 0)) ≤ ((-1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.ordered 2
    change 0 ≤ ((-1 : ℝ)*pair X 2 1) ∧ ((-1 : ℝ)*pair X 2 1) ≤ ((1 : ℝ)*pair X 2 0) ∧ ((1 : ℝ)*pair X 2 0) ≤ ((-1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have base7 : ((1 : ℝ)*T) ≤ (187821/100000 : ℝ) := by
    linarith only [f.Tcap]
  have base25 : ((1 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    linarith only [(f.coord 2 2).2]
  have base39 : ((-1 : ℝ)*X 1 2+(-1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order0.1]
  have base40 : ((-1 : ℝ)*X 1 1+(1 : ℝ)*X 1 2+(-1 : ℝ)*X 2 1+(1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order0.2.1]
  have base43 : ((-1 : ℝ)*N 0+(-1 : ℝ)*N 2+(1 : ℝ)*P 1) ≤ (0 : ℝ) := by
    linarith only [f.Ptriangle 1,f.sum]
  have base50 : ((-1 : ℝ)*X 0 0+(-1 : ℝ)*X 0 2+(-1 : ℝ)*X 2 0+(-1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order1.2.1]
  have base53 : ((-1 : ℝ)*N 0+(-1 : ℝ)*N 1+(1 : ℝ)*P 2) ≤ (0 : ℝ) := by
    linarith only [f.Ptriangle 2,f.sum]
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
  rcases hprev0 with ⟨ratio_s0_0,ratio_s0_1,ratio_s0_2⟩
  have s1_pow0 : (16411/25000 : ℝ) ^ (33/8 : ℝ) ≤ (8808450764708949153/50000000000000000000 : ℝ) := by
    have hpowers : (16411/25000 : ℝ)^33 ≤ (8808450764708949153/50000000000000000000 : ℝ)^8 := by
      have hnat : (16411 : ℕ)^33*50000000000000000000^8 ≤ 8808450764708949153^8*25000^33 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        16411 25000 8808450764708949153 50000000000000000000 33 8 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (16411/25000 : ℝ)) (X := (8808450764708949153/50000000000000000000 : ℝ)) (by norm_num) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have s1_corner0a : (58808450764708949153/50000000000000000000 : ℝ) ≤ (520060149247703/500000000000000 : ℝ) ^ (33/8 : ℝ) := by
    have hpowers : (58808450764708949153/50000000000000000000 : ℝ)^8 ≤ (520060149247703/500000000000000 : ℝ)^33 := by
      have hnat : (58808450764708949153 : ℕ)^8*500000000000000^33 ≤ 520060149247703^33*50000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        58808450764708949153 50000000000000000000 520060149247703 500000000000000 8 33 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (520060149247703/500000000000000 : ℝ)) (X := (58808450764708949153/50000000000000000000 : ℝ)) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have s1_corner0b : (33808450764708949153/25000000000000000000 : ℝ) ≤ (10759157008071759/10000000000000000 : ℝ) ^ (33/8 : ℝ) := by
    have hpowers : (33808450764708949153/25000000000000000000 : ℝ)^8 ≤ (10759157008071759/10000000000000000 : ℝ)^33 := by
      have hnat : (33808450764708949153 : ℕ)^8*10000000000000000^33 ≤ 10759157008071759^33*25000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        33808450764708949153 25000000000000000000 10759157008071759 10000000000000000 8 33 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10759157008071759/10000000000000000 : ℝ)) (X := (33808450764708949153/25000000000000000000 : ℝ)) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have major_s1_0 : P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0))+(20060149247703/328220000000000 : ℝ)*((1 : ℝ)*(X 1 1+X 2 1))+(357954023117699/6564400000000000 : ℝ)*((1 : ℝ)*(X 1 2+X 2 2)) := by
    have hh := chart_majorant (a := (33/8 : ℝ)) (rho := (16411/25000 : ℝ)) (alpha := (20060149247703/328220000000000 : ℝ)) (beta := (357954023117699/6564400000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s1_pow0,s1_corner0a]) (by linarith only [s1_pow0,s1_corner0b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, false, false], ![true, false, false]] hX 0 (by
        change ((1 : ℝ)*pair X 0 1) ≤ (16411/25000 : ℝ)*((1 : ℝ)*pair X 0 0)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s0_0])
    change lpNorm p (pair X 0) ≤ ((1 : ℝ)*pair X 0 0)+(20060149247703/328220000000000 : ℝ)*((1 : ℝ)*pair X 0 1)+(357954023117699/6564400000000000 : ℝ)*((1 : ℝ)*pair X 0 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s1_pow1 : (22041/25000 : ℝ) ^ (33/8 : ℝ) ≤ (29736959313408932857/50000000000000000000 : ℝ) := by
    have hpowers : (22041/25000 : ℝ)^33 ≤ (29736959313408932857/50000000000000000000 : ℝ)^8 := by
      have hnat : (22041 : ℕ)^33*50000000000000000000^8 ≤ 29736959313408932857^8*25000^33 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        22041 25000 29736959313408932857 50000000000000000000 33 8 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (22041/25000 : ℝ)) (X := (29736959313408932857/50000000000000000000 : ℝ)) (by norm_num) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have s1_corner1a : (79736959313408932857/50000000000000000000 : ℝ) ≤ (11197907835580261/10000000000000000 : ℝ) ^ (33/8 : ℝ) := by
    have hpowers : (79736959313408932857/50000000000000000000 : ℝ)^8 ≤ (11197907835580261/10000000000000000 : ℝ)^33 := by
      have hnat : (79736959313408932857 : ℕ)^8*10000000000000000^33 ≤ 11197907835580261^33*50000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        79736959313408932857 50000000000000000000 11197907835580261 10000000000000000 8 33 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (11197907835580261/10000000000000000 : ℝ)) (X := (79736959313408932857/50000000000000000000 : ℝ)) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have s1_corner1b : (54736959313408932857/25000000000000000000 : ℝ) ≤ (1209224190315251/1000000000000000 : ℝ) ^ (33/8 : ℝ) := by
    have hpowers : (54736959313408932857/25000000000000000000 : ℝ)^8 ≤ (1209224190315251/1000000000000000 : ℝ)^33 := by
      have hnat : (54736959313408932857 : ℕ)^8*1000000000000000^33 ≤ 1209224190315251^33*25000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        54736959313408932857 25000000000000000000 1209224190315251 1000000000000000 8 33 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (1209224190315251/1000000000000000 : ℝ)) (X := (54736959313408932857/25000000000000000000 : ℝ)) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have major_s1_1 : P 1 ≤ ((-1 : ℝ)*(X 0 1+X 2 1))+(133100870620029/979600000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 2 0))+(894334067572249/8816400000000000 : ℝ)*((-1 : ℝ)*(X 0 2+X 2 2)) := by
    have hh := chart_majorant (a := (33/8 : ℝ)) (rho := (22041/25000 : ℝ)) (alpha := (133100870620029/979600000000000 : ℝ)) (beta := (894334067572249/8816400000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s1_pow1,s1_corner1a]) (by linarith only [s1_pow1,s1_corner1b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, false, false], ![true, false, false]] hX 1 (by
        change ((1 : ℝ)*pair X 1 0) ≤ (22041/25000 : ℝ)*((-1 : ℝ)*pair X 1 1)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s0_1])
    change lpNorm p (pair X 1) ≤ ((-1 : ℝ)*pair X 1 1)+(133100870620029/979600000000000 : ℝ)*((1 : ℝ)*pair X 1 0)+(894334067572249/8816400000000000 : ℝ)*((-1 : ℝ)*pair X 1 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s1_pow2 : (45559/50000 : ℝ) ^ (33/8 : ℝ) ≤ (68134525652085858239/100000000000000000000 : ℝ) := by
    have hpowers : (45559/50000 : ℝ)^33 ≤ (68134525652085858239/100000000000000000000 : ℝ)^8 := by
      have hnat : (45559 : ℕ)^33*100000000000000000000^8 ≤ 68134525652085858239^8*50000^33 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        45559 50000 68134525652085858239 100000000000000000000 33 8 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (45559/50000 : ℝ)) (X := (68134525652085858239/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have s1_corner2a : (168134525652085858239/100000000000000000000 : ℝ) ≤ (11342393333496921/10000000000000000 : ℝ) ^ (33/8 : ℝ) := by
    have hpowers : (168134525652085858239/100000000000000000000 : ℝ)^8 ≤ (11342393333496921/10000000000000000 : ℝ)^33 := by
      have hnat : (168134525652085858239 : ℕ)^8*10000000000000000^33 ≤ 11342393333496921^33*100000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        168134525652085858239 100000000000000000000 11342393333496921 10000000000000000 8 33 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (11342393333496921/10000000000000000 : ℝ)) (X := (168134525652085858239/100000000000000000000 : ℝ)) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have s1_corner2b : (118134525652085858239/50000000000000000000 : ℝ) ≤ (12317508472957201/10000000000000000 : ℝ) ^ (33/8 : ℝ) := by
    have hpowers : (118134525652085858239/50000000000000000000 : ℝ)^8 ≤ (12317508472957201/10000000000000000 : ℝ)^33 := by
      have hnat : (118134525652085858239 : ℕ)^8*10000000000000000^33 ≤ 12317508472957201^33*50000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        118134525652085858239 50000000000000000000 12317508472957201 10000000000000000 8 33 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (12317508472957201/10000000000000000 : ℝ)) (X := (118134525652085858239/50000000000000000000 : ℝ)) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have major_s1_2 : P 2 ≤ ((-1 : ℝ)*(X 0 2+X 1 2))+(1342393333496921/9111800000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 1 0))+(24377878486507/227795000000000 : ℝ)*((-1 : ℝ)*(X 0 1+X 1 1)) := by
    have hh := chart_majorant (a := (33/8 : ℝ)) (rho := (45559/50000 : ℝ)) (alpha := (1342393333496921/9111800000000000 : ℝ)) (beta := (24377878486507/227795000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s1_pow2,s1_corner2a]) (by linarith only [s1_pow2,s1_corner2b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, false, false], ![true, false, false]] hX 2 (by
        change ((1 : ℝ)*pair X 2 0) ≤ (45559/50000 : ℝ)*((-1 : ℝ)*pair X 2 2)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s0_2])
    change lpNorm p (pair X 2) ≤ ((-1 : ℝ)*pair X 2 2)+(1342393333496921/9111800000000000 : ℝ)*((1 : ℝ)*pair X 2 0)+(24377878486507/227795000000000 : ℝ)*((-1 : ℝ)*pair X 2 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have sp_s1_0 : ((1154009/156250000 : ℝ)*X 0 0+(-5898731459/10000000000 : ℝ)*X 0 1+(-5858027331/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c304036_s1_s1_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_1 : ((6124554227/10000000000 : ℝ)*X 1 0+(3308424653/10000000000 : ℝ)*X 1 1+(-1667623781/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c304036_s1_s1_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_2 : ((6055235493/10000000000 : ℝ)*X 2 0+(-1674970583/5000000000 : ℝ)*X 2 1+(3377100667/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c304036_s1_s1_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_3 : ((1 : ℝ)*X 1 0+(1 : ℝ)*X 2 0+(-1 : ℝ)*P 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c304036_s1_s1_3 p hpa hpb (pair X 0)
    change _ ≤ P 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_6 : ((4944843301/10000000000 : ℝ)*X 0 0+(-4005666041/10000000000 : ℝ)*X 0 1+(-994506247/2500000000 : ℝ)*X 0 2+(4944843301/10000000000 : ℝ)*X 1 0+(-4005666041/10000000000 : ℝ)*X 1 1+(-994506247/2500000000 : ℝ)*X 1 2+(4944843301/10000000000 : ℝ)*X 2 0+(-4005666041/10000000000 : ℝ)*X 2 1+(-994506247/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c304036_s1_s1_6 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_7 : ((26401611/1000000000 : ℝ)*X 0 0+(-1692697381/2500000000 : ℝ)*X 0 1+(-975073321/2000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c304036_s1_s1_7 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_8 : ((4510266171/10000000000 : ℝ)*X 1 0+(5763362311/10000000000 : ℝ)*X 1 1+(-3085953/12500000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c304036_s1_s1_8 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_9 : ((2781350327/5000000000 : ℝ)*X 2 0+(-294205689/2500000000 : ℝ)*X 2 1+(5656209179/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c304036_s1_s1_9 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_13 : ((1062531391/2000000000 : ℝ)*X 0 0+(-1581547407/5000000000 : ℝ)*X 0 1+(-4389506723/10000000000 : ℝ)*X 0 2+(1062531391/2000000000 : ℝ)*X 1 0+(-1581547407/5000000000 : ℝ)*X 1 1+(-4389506723/10000000000 : ℝ)*X 1 2+(1062531391/2000000000 : ℝ)*X 2 0+(-1581547407/5000000000 : ℝ)*X 2 1+(-4389506723/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c304036_s1_s1_13 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_14 : ((74852113/5000000000 : ℝ)*X 0 0+(-1164064159/2500000000 : ℝ)*X 0 1+(-1401037803/2000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c304036_s1_s1_14 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_15 : ((3482744587/10000000000 : ℝ)*X 1 0+(136423661/400000000 : ℝ)*X 1 1+(-1478837993/2500000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c304036_s1_s1_15 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_16 : ((1622307917/2000000000 : ℝ)*X 2 0+(-178370243/1250000000 : ℝ)*X 2 1+(2474932013/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c304036_s1_s1_16 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_19 : ((7103069801/10000000000 : ℝ)*X 0 0+(-1070723851/5000000000 : ℝ)*X 0 1+(-3221739499/10000000000 : ℝ)*X 0 2+(7103069801/10000000000 : ℝ)*X 1 0+(-1070723851/5000000000 : ℝ)*X 1 1+(-3221739499/10000000000 : ℝ)*X 1 2+(7103069801/10000000000 : ℝ)*X 2 0+(-1070723851/5000000000 : ℝ)*X 2 1+(-3221739499/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c304036_s1_s1_19 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_20 : ((164597261/10000000000 : ℝ)*X 0 0+(-3539410113/5000000000 : ℝ)*X 0 1+(-1141779377/2500000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c304036_s1_s1_20 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_21 : ((4042684953/5000000000 : ℝ)*X 1 0+(2647613729/10000000000 : ℝ)*X 1 1+(-1261861421/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c304036_s1_s1_21 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_22 : ((903473531/2500000000 : ℝ)*X 2 0+(-692207613/1250000000 : ℝ)*X 2 1+(464582469/1250000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c304036_s1_s1_22 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_26 : ((3504158161/5000000000 : ℝ)*X 0 0+(-197710701/625000000 : ℝ)*X 0 1+(-468276933/2000000000 : ℝ)*X 0 2+(3504158161/5000000000 : ℝ)*X 1 0+(-197710701/625000000 : ℝ)*X 1 1+(-468276933/2000000000 : ℝ)*X 1 2+(3504158161/5000000000 : ℝ)*X 2 0+(-197710701/625000000 : ℝ)*X 2 1+(-468276933/2000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c304036_s1_s1_26 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have ratio_s1_0 : (0 : ℝ) ≤ ((15491/50000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(15491/50000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (7221526261814794782182432213267/1098624459780600000000000000000000000 : ℝ) := by norm_num
    linear_combination (156359062347/1000000000000 : ℝ)*(base7) + (3062971/1000000000000 : ℝ)*(base25) + (108970572753/200000000000 : ℝ)*(base39) + (266240842487/1000000000000 : ℝ)*(base50) + (1812828755837/1000000000000 : ℝ)*(major_s1_0) + (1812828755837/1000000000000 : ℝ)*(major_s1_1) + (1812828755837/1000000000000 : ℝ)*(major_s1_2) + (94239553/1000000000000 : ℝ)*(sp_s1_0) + (59576213/500000000000 : ℝ)*(sp_s1_6) + (1166219842889/500000000000 : ℝ)*(sp_s1_7) + (2332533925331/1000000000000 : ℝ)*(sp_s1_8) + (466504163957/200000000000 : ℝ)*(sp_s1_9) + (1351469587013/1000000000000 : ℝ)*(sp_s1_13) + (5021287/500000000000 : ℝ)*(sp_s1_22) + (1195229677091/1000000000000 : ℝ)*(f.failure) + (2332533925331/1000000000000 : ℝ)*(f.sum) + (32450784279721590207/44629596400000000000000000000000 : ℝ)*base62 + (60372242243011/91118000000000000000000000 : ℝ)*base65 + (4070446028305387/8816400000000000000000000000 : ℝ)*base67 + (7344589803407683/9111800000000000000000000000 : ℝ)*base68 + (3493941417971662839/14953374980000000000000000000000 : ℝ)*base71 + (3294939274953343/6564400000000000000000000000 : ℝ)*base73 + (678064573498447/979600000000000000000000000 : ℝ)*base74 + (99555499492499/328220000000000000000000000 : ℝ)*base77 + (249307667464396469/723429702000000000000000000000 : ℝ)*base79 + (1/1000000000000 : ℝ)*base84 + (5769/12500000000000000 : ℝ)*base87 + (5769/12500000000000000 : ℝ)*base89 + (5769/12500000000000000 : ℝ)*base91 + (1/1000000000000 : ℝ)*base93 + hcertificate_margin
  have ratio_s1_1 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-73921/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(-73921/100000 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (3121727162769587590111277507147/274656114945150000000000000000000000 : ℝ) := by norm_num
    linear_combination (849464491601/1000000000000 : ℝ)*(base7) + (103056589951/500000000000 : ℝ)*(base40) + (607/64000000 : ℝ)*(base53) + (541544131247/125000000000 : ℝ)*(major_s1_0) + (197172383719/100000000000 : ℝ)*(major_s1_1) + (123232147051/62500000000 : ℝ)*(major_s1_2) + (3620933/250000000000 : ℝ)*(sp_s1_0) + (1120761/31250000000 : ℝ)*(sp_s1_1) + (1180314606393/500000000000 : ℝ)*(sp_s1_3) + (3637021/500000000000 : ℝ)*(sp_s1_9) + (422320740503/200000000000 : ℝ)*(sp_s1_14) + (422316464379/200000000000 : ℝ)*(sp_s1_15) + (105581019829/50000000000 : ℝ)*(sp_s1_16) + (16792628691/7812500000 : ℝ)*(sp_s1_19) + (1299991980847/1000000000000 : ℝ)*(f.failure) + (1055813835311/500000000000 : ℝ)*(f.sum) + (1237890528221781191/22314798200000000000000000000000 : ℝ)*base62 + (11777580171687/28474375000000000000000000 : ℝ)*base65 + (54147197469743/176328000000000000000000000 : ℝ)*base66 + (724780583577131/2277950000000000000000000000 : ℝ)*base68 + (3050038840914266997/7476687490000000000000000000000 : ℝ)*base71 + (569048318629967/820550000000000000000000000 : ℝ)*base72 + (15197711557297/19592000000000000000000000 : ℝ)*base74 + (37749137680303/41027500000000000000000000 : ℝ)*base77 + (25129372063681534733/72342970200000000000000000000000 : ℝ)*base78 + (3273/12500000000000000 : ℝ)*base87 + (3273/12500000000000000 : ℝ)*base89 + (9227/12500000000000000 : ℝ)*base90 + hcertificate_margin
  have ratio_s1_2 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-74611/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-74611/100000 : ℝ)*X 1 2) := by
    have hcertificate_margin : (0 : ℝ) ≤ (5445169977044152345544966354927/1098624459780600000000000000000000000 : ℝ) := by norm_num
    linear_combination (418652453673/500000000000 : ℝ)*(base7) + (85909735401/200000000000 : ℝ)*(base39) + (1659929/500000000000 : ℝ)*(base40) + (1111633/200000000000 : ℝ)*(base43) + (2099217651117/1000000000000 : ℝ)*(major_s1_0) + (2099212092953/1000000000000 : ℝ)*(major_s1_1) + (2099217651117/1000000000000 : ℝ)*(major_s1_2) + (21138007/1000000000000 : ℝ)*(sp_s1_2) + (1865511/62500000000 : ℝ)*(sp_s1_7) + (867259/1000000000000 : ℝ)*(sp_s1_8) + (1145067940081/500000000000 : ℝ)*(sp_s1_20) + (572542604811/250000000000 : ℝ)*(sp_s1_21) + (2290144590331/1000000000000 : ℝ)*(sp_s1_22) + (555338946903/250000000000 : ℝ)*(sp_s1_26) + (692025440133/500000000000 : ℝ)*(f.failure) + (2290171286503/1000000000000 : ℝ)*(f.sum) + (8953304973747511971/44629596400000000000000000000000 : ℝ)*base62 + (51422636980993/227795000000000000000000000 : ℝ)*base64 + (3439107304378543/8816400000000000000000000000 : ℝ)*base67 + (7584791579671303/9111800000000000000000000000 : ℝ)*base68 + (5664329963934568161/14953374980000000000000000000000 : ℝ)*base70 + (5074424152857543/6564400000000000000000000000 : ℝ)*base73 + (569667731204003/979600000000000000000000000 : ℝ)*base74 + (244361529192633/328220000000000000000000000 : ℝ)*base76 + (12450080144492538499/36171485100000000000000000000000 : ℝ)*base79 + (297/6250000000000000 : ℝ)*base87 + (5953/6250000000000000 : ℝ)*base88 + (297/6250000000000000 : ℝ)*base91 + hcertificate_margin
  exact ⟨ratio_s1_0,ratio_s1_1,ratio_s1_2⟩

end HlawkaSchatten.DiagonalCutoff4

theorem solution (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (18959/12500 : ℝ) (187821/100000 : ℝ) (76617/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, false, false], ![true, false, false]])
    (hprev0 : (0 : ℝ) ≤ ((16411/25000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(16411/25000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-22041/25000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(-22041/25000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-45559/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-45559/50000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((15491/50000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(15491/50000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-73921/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(-73921/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-74611/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-74611/100000 : ℝ)*X 1 2) := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c304036_s1 p hpa hpb X hX hprev0

#print axioms solution
