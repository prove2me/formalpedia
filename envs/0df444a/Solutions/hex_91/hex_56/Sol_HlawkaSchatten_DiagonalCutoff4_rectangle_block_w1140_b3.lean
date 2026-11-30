-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1140_b3
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T15:31:35.483542+00:00
-- url     : https://prove2.me/submissions/4fecc5ff-c770-4fc5-8bab-bd62b2c68ae1

import Theorems.hex_2f.hex_cb.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_majorant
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
theorem frame_box_of_interval_base {p k A d ell u v w rho lo : ℝ}
    (base : ∀ X : Fin 3 → Fin 3 → ℝ, Frame p k A d X →
      (∀ i h, i ≠ h → 0 ≤ pair X i h) →
      (∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i) →
      (∀ i h, i ≠ h → lo*pair X i i ≤ pair X i h) →
      -u ≤ X 0 0 ∧ X 0 0 ≤ -ell ∧ v ≤ X 0 1 ∧ X 0 1 ≤ w)
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p k A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i)
    (hlower : ∀ i h, i ≠ h → lo*pair X i i ≤ pair X i h) :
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
    · intro i j hij
      rw [pair_relabel]
      exact hlower (e i) (e j) (e.injective.ne hij)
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

theorem frame_interval_of_base {p k A d rho lo R L : ℝ}
    (base : ∀ X : Fin 3 → Fin 3 → ℝ, Frame p k A d X →
      (∀ i h, i ≠ h → 0 ≤ pair X i h) →
      (∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i) →
      (∀ i h, i ≠ h → lo*pair X i i ≤ pair X i h) →
      L*pair X 0 0 ≤ pair X 0 1 ∧ pair X 0 1 ≤ R*pair X 0 0)
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p k A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i)
    (hlower : ∀ i h, i ≠ h → lo*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → L*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ R*pair X i i := by
  have permuted (e : Equiv.Perm (Fin 3)) :
      L*pair X (e 0) (e 0) ≤ pair X (e 0) (e 1) ∧
        pair X (e 0) (e 1) ≤ R*pair X (e 0) (e 0) := by
    have hh := base (relabel e X) (frame_relabel hX e)
      (fun i j hij => by rw [pair_relabel];exact hsign (e i) (e j) (e.injective.ne hij))
      (fun i j hij => by rw [pair_relabel];exact hratio (e i) (e j) (e.injective.ne hij))
      (fun i j hij => by rw [pair_relabel];exact hlower (e i) (e j) (e.injective.ne hij))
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


theorem rectangle_pair_majorant {p a lo hi c alpha : ℝ}
    (hp : 1 ≤ p) (ha : 0 < a) (hap : a ≤ p)
    (hlo : 0 ≤ lo) (hlohi : lo < hi) (hhi : hi ≤ 1) (halpha : 0 ≤ alpha)
    (hc : 1 ≤ c+2*alpha*lo)
    (hcorner00 : 1+2*lo^a ≤ (c+2*alpha*lo)^a)
    (hcorner10 : 1+hi^a+lo^a ≤ (c+alpha*(hi+lo))^a)
    (hcorner11 : 1+2*hi^a ≤ (c+2*alpha*hi)^a)
    (X : Fin 3 → Fin 3 → ℝ)
    (hmain : ∀ i, 0 ≤ pair X i i)
    (hlower : ∀ i h, i ≠ h → lo*pair X i i ≤ pair X i h)
    (hupper : ∀ i h, i ≠ h → |pair X i h| ≤ hi*pair X i i)
    (i j l : Fin 3) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    lpNorm p (pair X i) ≤ c*pair X i i+alpha*(pair X i j+pair X i l) := by
  have hh := rectangle_majorant hp ha hap hlo hlohi hhi halpha hc hcorner00 hcorner10 hcorner11
    (hmain i) (hlower i j hij) ((le_abs_self _).trans (hupper i j hij))
    (hlower i l hil) ((le_abs_self _).trans (hupper i l hil))
  have he : lpNorm p (pair X i) =
      (|pair X i i|^p+|pair X i j|^p+|pair X i l|^p)^(1/p) := by
    simp only [lpNorm,Real.norm_eq_abs]
    congr 1
    fin_cases i <;> fin_cases j <;> fin_cases l <;> try contradiction
    all_goals simp [Fin.sum_univ_three] <;> ring
  rw [he]
  exact hh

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
theorem support_rectangle_w1140_box_0 (p : ℝ) (hpa : (2083/512 : ℝ) ≤ p) (hpb : p ≤ (8333/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (-1020443303/5000000000 : ℝ)*x 0 + (5376338357/10000000000 : ℝ)*x 1 + (168010573/312500000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1020443303/5000000000 : ℝ)^8333 ≤ (12159613186081/100000000000000 : ℝ)^6285 := by
    have hnat : (1020443303 : ℕ)^8333*100000000000000^6285 ≤ 12159613186081^6285*5000000000^8333 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1020443303 5000000000 12159613186081 100000000000000 8333 6285 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5376338357/10000000000 : ℝ)^8333 ≤ (4392019351173/10000000000000 : ℝ)^6285 := by
    have hnat : (5376338357 : ℕ)^8333*10000000000000^6285 ≤ 4392019351173^6285*10000000000^8333 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5376338357 10000000000 4392019351173 10000000000000 8333 6285 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (168010573/312500000 : ℝ)^8333 ≤ (10980048321069/25000000000000 : ℝ)^6285 := by
    have hnat : (168010573 : ℕ)^8333*25000000000000^6285 ≤ 10980048321069^6285*312500000^8333 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      168010573 312500000 10980048321069 25000000000000 8333 6285 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8333/2048 : ℝ)) 8333 6285 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1020443303/5000000000 : ℝ), (5376338357/10000000000 : ℝ), (168010573/312500000 : ℝ)] ![(12159613186081/100000000000000 : ℝ), (4392019351173/10000000000000 : ℝ), (10980048321069/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1020443303/5000000000 : ℝ)|^8333 ≤ (12159613186081/100000000000000 : ℝ)^6285
        have hw : |(-1020443303/5000000000 : ℝ)|=(1020443303/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5376338357/10000000000 : ℝ)|^8333 ≤ (4392019351173/10000000000000 : ℝ)^6285
        have hw : |(5376338357/10000000000 : ℝ)|=(5376338357/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(168010573/312500000 : ℝ)|^8333 ≤ (10980048321069/25000000000000 : ℝ)^6285
        have hw : |(168010573/312500000 : ℝ)|=(168010573/312500000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1140_box_1 (p : ℝ) (hpa : (2083/512 : ℝ) ≤ p) (hpb : p ≤ (8333/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (529596479/1000000000 : ℝ)*x 0 + (-2149882069/10000000000 : ℝ)*x 1 + (2688169197/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (529596479/1000000000 : ℝ)^8333 ≤ (8610356902843/20000000000000 : ℝ)^6285 := by
    have hnat : (529596479 : ℕ)^8333*20000000000000^6285 ≤ 8610356902843^6285*1000000000^8333 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      529596479 1000000000 8610356902843 20000000000000 8333 6285 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2149882069/10000000000 : ℝ)^8333 ≤ (13028021555847/100000000000000 : ℝ)^6285 := by
    have hnat : (2149882069 : ℕ)^8333*100000000000000^6285 ≤ 13028021555847^6285*10000000000^8333 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2149882069 10000000000 13028021555847 100000000000000 8333 6285 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2688169197/5000000000 : ℝ)^8333 ≤ (21960096956241/50000000000000 : ℝ)^6285 := by
    have hnat : (2688169197 : ℕ)^8333*50000000000000^6285 ≤ 21960096956241^6285*5000000000^8333 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2688169197 5000000000 21960096956241 50000000000000 8333 6285 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8333/2048 : ℝ)) 8333 6285 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(529596479/1000000000 : ℝ), (-2149882069/10000000000 : ℝ), (2688169197/5000000000 : ℝ)] ![(8610356902843/20000000000000 : ℝ), (13028021555847/100000000000000 : ℝ), (21960096956241/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(529596479/1000000000 : ℝ)|^8333 ≤ (8610356902843/20000000000000 : ℝ)^6285
        have hw : |(529596479/1000000000 : ℝ)|=(529596479/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2149882069/10000000000 : ℝ)|^8333 ≤ (13028021555847/100000000000000 : ℝ)^6285
        have hw : |(-2149882069/10000000000 : ℝ)|=(2149882069/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2688169197/5000000000 : ℝ)|^8333 ≤ (21960096956241/50000000000000 : ℝ)^6285
        have hw : |(2688169197/5000000000 : ℝ)|=(2688169197/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1140_box_2 (p : ℝ) (hpa : (2083/512 : ℝ) ≤ p) (hpb : p ≤ (8333/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (661995651/1250000000 : ℝ)*x 0 + (2688169129/5000000000 : ℝ)*x 1 + (-2149881691/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (661995651/1250000000 : ℝ)^8333 ≤ (43051789019461/100000000000000 : ℝ)^6285 := by
    have hnat : (661995651 : ℕ)^8333*100000000000000^6285 ≤ 43051789019461^6285*1250000000^8333 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      661995651 1250000000 43051789019461 100000000000000 8333 6285 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2688169129/5000000000 : ℝ)^8333 ≤ (5490024054931/12500000000000 : ℝ)^6285 := by
    have hnat : (2688169129 : ℕ)^8333*12500000000000^6285 ≤ 5490024054931^6285*5000000000^8333 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2688169129 5000000000 5490024054931 12500000000000 8333 6285 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2149881691/10000000000 : ℝ)^8333 ≤ (13028018518799/100000000000000 : ℝ)^6285 := by
    have hnat : (2149881691 : ℕ)^8333*100000000000000^6285 ≤ 13028018518799^6285*10000000000^8333 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2149881691 10000000000 13028018518799 100000000000000 8333 6285 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8333/2048 : ℝ)) 8333 6285 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(661995651/1250000000 : ℝ), (2688169129/5000000000 : ℝ), (-2149881691/10000000000 : ℝ)] ![(43051789019461/100000000000000 : ℝ), (5490024054931/12500000000000 : ℝ), (13028018518799/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(661995651/1250000000 : ℝ)|^8333 ≤ (43051789019461/100000000000000 : ℝ)^6285
        have hw : |(661995651/1250000000 : ℝ)|=(661995651/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2688169129/5000000000 : ℝ)|^8333 ≤ (5490024054931/12500000000000 : ℝ)^6285
        have hw : |(2688169129/5000000000 : ℝ)|=(2688169129/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2149881691/10000000000 : ℝ)|^8333 ≤ (13028018518799/100000000000000 : ℝ)^6285
        have hw : |(-2149881691/10000000000 : ℝ)|=(2149881691/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1140_box_3 (p : ℝ) (hpa : (2083/512 : ℝ) ≤ p) (hpb : p ≤ (8333/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (17470801/39062500 : ℝ)*x 0 + (4313283019/10000000000 : ℝ)*x 1 + (4313282727/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (17470801/39062500 : ℝ)^8333 ≤ (2150619616307/6250000000000 : ℝ)^6285 := by
    have hnat : (17470801 : ℕ)^8333*6250000000000^6285 ≤ 2150619616307^6285*39062500^8333 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      17470801 39062500 2150619616307 6250000000000 8333 6285 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4313283019/10000000000 : ℝ)^8333 ≤ (2049690283403/6250000000000 : ℝ)^6285 := by
    have hnat : (4313283019 : ℕ)^8333*6250000000000^6285 ≤ 2049690283403^6285*10000000000^8333 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4313283019 10000000000 2049690283403 6250000000000 8333 6285 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4313282727/10000000000 : ℝ)^8333 ≤ (6559008318169/20000000000000 : ℝ)^6285 := by
    have hnat : (4313282727 : ℕ)^8333*20000000000000^6285 ≤ 6559008318169^6285*10000000000^8333 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4313282727 10000000000 6559008318169 20000000000000 8333 6285 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8333/2048 : ℝ)) 8333 6285 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(17470801/39062500 : ℝ), (4313283019/10000000000 : ℝ), (4313282727/10000000000 : ℝ)] ![(2150619616307/6250000000000 : ℝ), (2049690283403/6250000000000 : ℝ), (6559008318169/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(17470801/39062500 : ℝ)|^8333 ≤ (2150619616307/6250000000000 : ℝ)^6285
        have hw : |(17470801/39062500 : ℝ)|=(17470801/39062500 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4313283019/10000000000 : ℝ)|^8333 ≤ (2049690283403/6250000000000 : ℝ)^6285
        have hw : |(4313283019/10000000000 : ℝ)|=(4313283019/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4313282727/10000000000 : ℝ)|^8333 ≤ (6559008318169/20000000000000 : ℝ)^6285
        have hw : |(4313282727/10000000000 : ℝ)|=(4313282727/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1140_box_4 (p : ℝ) (hpa : (2083/512 : ℝ) ≤ p) (hpb : p ≤ (8333/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (-574048541/2500000000 : ℝ)*x 0 + (1320278483/2500000000 : ℝ)*x 1 + (1056222839/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (574048541/2500000000 : ℝ)^8333 ≤ (14216409814307/100000000000000 : ℝ)^6285 := by
    have hnat : (574048541 : ℕ)^8333*100000000000000^6285 ≤ 14216409814307^6285*2500000000^8333 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      574048541 2500000000 14216409814307 100000000000000 8333 6285 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1320278483/2500000000 : ℝ)^8333 ≤ (42891793672397/100000000000000 : ℝ)^6285 := by
    have hnat : (1320278483 : ℕ)^8333*100000000000000^6285 ≤ 42891793672397^6285*2500000000^8333 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1320278483 2500000000 42891793672397 100000000000000 8333 6285 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1056222839/2000000000 : ℝ)^8333 ≤ (10722949126111/25000000000000 : ℝ)^6285 := by
    have hnat : (1056222839 : ℕ)^8333*25000000000000^6285 ≤ 10722949126111^6285*2000000000^8333 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1056222839 2000000000 10722949126111 25000000000000 8333 6285 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8333/2048 : ℝ)) 8333 6285 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-574048541/2500000000 : ℝ), (1320278483/2500000000 : ℝ), (1056222839/2000000000 : ℝ)] ![(14216409814307/100000000000000 : ℝ), (42891793672397/100000000000000 : ℝ), (10722949126111/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-574048541/2500000000 : ℝ)|^8333 ≤ (14216409814307/100000000000000 : ℝ)^6285
        have hw : |(-574048541/2500000000 : ℝ)|=(574048541/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1320278483/2500000000 : ℝ)|^8333 ≤ (42891793672397/100000000000000 : ℝ)^6285
        have hw : |(1320278483/2500000000 : ℝ)|=(1320278483/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1056222839/2000000000 : ℝ)|^8333 ≤ (10722949126111/25000000000000 : ℝ)^6285
        have hw : |(1056222839/2000000000 : ℝ)|=(1056222839/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1140_box_5 (p : ℝ) (hpa : (2083/512 : ℝ) ≤ p) (hpb : p ≤ (8333/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (1340811007/2500000000 : ℝ)*x 0 + (-1093667139/5000000000 : ℝ)*x 1 + (1056222787/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1340811007/2500000000 : ℝ)^8333 ≤ (43778423447613/100000000000000 : ℝ)^6285 := by
    have hnat : (1340811007 : ℕ)^8333*100000000000000^6285 ≤ 43778423447613^6285*2500000000^8333 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1340811007 2500000000 43778423447613 100000000000000 8333 6285 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1093667139/5000000000 : ℝ)^8333 ≤ (1666222853477/12500000000000 : ℝ)^6285 := by
    have hnat : (1093667139 : ℕ)^8333*12500000000000^6285 ≤ 1666222853477^6285*5000000000^8333 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1093667139 5000000000 1666222853477 12500000000000 8333 6285 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1056222787/2000000000 : ℝ)^8333 ≤ (42891793704701/100000000000000 : ℝ)^6285 := by
    have hnat : (1056222787 : ℕ)^8333*100000000000000^6285 ≤ 42891793704701^6285*2000000000^8333 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1056222787 2000000000 42891793704701 100000000000000 8333 6285 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8333/2048 : ℝ)) 8333 6285 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1340811007/2500000000 : ℝ), (-1093667139/5000000000 : ℝ), (1056222787/2000000000 : ℝ)] ![(43778423447613/100000000000000 : ℝ), (1666222853477/12500000000000 : ℝ), (42891793704701/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1340811007/2500000000 : ℝ)|^8333 ≤ (43778423447613/100000000000000 : ℝ)^6285
        have hw : |(1340811007/2500000000 : ℝ)|=(1340811007/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1093667139/5000000000 : ℝ)|^8333 ≤ (1666222853477/12500000000000 : ℝ)^6285
        have hw : |(-1093667139/5000000000 : ℝ)|=(1093667139/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1056222787/2000000000 : ℝ)|^8333 ≤ (42891793704701/100000000000000 : ℝ)^6285
        have hw : |(1056222787/2000000000 : ℝ)|=(1056222787/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1140_box_6 (p : ℝ) (hpa : (2083/512 : ℝ) ≤ p) (hpb : p ≤ (8333/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (41900343/78125000 : ℝ)*x 0 + (1320278491/2500000000 : ℝ)*x 1 + (-2187334407/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (41900343/78125000 : ℝ)^8333 ≤ (2188921105281/5000000000000 : ℝ)^6285 := by
    have hnat : (41900343 : ℕ)^8333*5000000000000^6285 ≤ 2188921105281^6285*78125000^8333 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      41900343 78125000 2188921105281 5000000000000 8333 6285 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1320278491/2500000000 : ℝ)^8333 ≤ (2144589700849/5000000000000 : ℝ)^6285 := by
    have hnat : (1320278491 : ℕ)^8333*5000000000000^6285 ≤ 2144589700849^6285*2500000000^8333 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1320278491 2500000000 2144589700849 5000000000000 8333 6285 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2187334407/10000000000 : ℝ)^8333 ≤ (13329783870119/100000000000000 : ℝ)^6285 := by
    have hnat : (2187334407 : ℕ)^8333*100000000000000^6285 ≤ 13329783870119^6285*10000000000^8333 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2187334407 10000000000 13329783870119 100000000000000 8333 6285 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8333/2048 : ℝ)) 8333 6285 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(41900343/78125000 : ℝ), (1320278491/2500000000 : ℝ), (-2187334407/10000000000 : ℝ)] ![(2188921105281/5000000000000 : ℝ), (2144589700849/5000000000000 : ℝ), (13329783870119/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(41900343/78125000 : ℝ)|^8333 ≤ (2188921105281/5000000000000 : ℝ)^6285
        have hw : |(41900343/78125000 : ℝ)|=(41900343/78125000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1320278491/2500000000 : ℝ)|^8333 ≤ (2144589700849/5000000000000 : ℝ)^6285
        have hw : |(1320278491/2500000000 : ℝ)|=(1320278491/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2187334407/10000000000 : ℝ)|^8333 ≤ (13329783870119/100000000000000 : ℝ)^6285
        have hw : |(-2187334407/10000000000 : ℝ)|=(2187334407/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1140_box_7 (p : ℝ) (hpa : (2083/512 : ℝ) ≤ p) (hpb : p ≤ (8333/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (4257029209/10000000000 : ℝ)*x 0 + (4421009937/10000000000 : ℝ)*x 1 + (884201989/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4257029209/10000000000 : ℝ)^8333 ≤ (1611458394381/5000000000000 : ℝ)^6285 := by
    have hnat : (4257029209 : ℕ)^8333*5000000000000^6285 ≤ 1611458394381^6285*10000000000^8333 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4257029209 10000000000 1611458394381 5000000000000 8333 6285 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4421009937/10000000000 : ℝ)^8333 ≤ (33885416007889/100000000000000 : ℝ)^6285 := by
    have hnat : (4421009937 : ℕ)^8333*100000000000000^6285 ≤ 33885416007889^6285*10000000000^8333 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4421009937 10000000000 33885416007889 100000000000000 8333 6285 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (884201989/2000000000 : ℝ)^8333 ≤ (16942708044593/50000000000000 : ℝ)^6285 := by
    have hnat : (884201989 : ℕ)^8333*50000000000000^6285 ≤ 16942708044593^6285*2000000000^8333 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      884201989 2000000000 16942708044593 50000000000000 8333 6285 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8333/2048 : ℝ)) 8333 6285 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4257029209/10000000000 : ℝ), (4421009937/10000000000 : ℝ), (884201989/2000000000 : ℝ)] ![(1611458394381/5000000000000 : ℝ), (33885416007889/100000000000000 : ℝ), (16942708044593/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4257029209/10000000000 : ℝ)|^8333 ≤ (1611458394381/5000000000000 : ℝ)^6285
        have hw : |(4257029209/10000000000 : ℝ)|=(4257029209/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4421009937/10000000000 : ℝ)|^8333 ≤ (33885416007889/100000000000000 : ℝ)^6285
        have hw : |(4421009937/10000000000 : ℝ)|=(4421009937/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(884201989/2000000000 : ℝ)|^8333 ≤ (16942708044593/50000000000000 : ℝ)^6285
        have hw : |(884201989/2000000000 : ℝ)|=(884201989/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1140_box_8 (p : ℝ) (hpa : (2083/512 : ℝ) ≤ p) (hpb : p ≤ (8333/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (-2242807763/10000000000 : ℝ)*x 0 + (5216356121/10000000000 : ℝ)*x 1 + (538594683/1000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2242807763/10000000000 : ℝ)^8333 ≤ (13779842617937/100000000000000 : ℝ)^6285 := by
    have hnat : (2242807763 : ℕ)^8333*100000000000000^6285 ≤ 13779842617937^6285*10000000000^8333 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2242807763 10000000000 13779842617937 100000000000000 8333 6285 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5216356121/10000000000 : ℝ)^8333 ≤ (21097931479823/50000000000000 : ℝ)^6285 := by
    have hnat : (5216356121 : ℕ)^8333*50000000000000^6285 ≤ 21097931479823^6285*10000000000^8333 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5216356121 10000000000 21097931479823 50000000000000 8333 6285 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (538594683/1000000000 : ℝ)^8333 ≤ (22012147209537/50000000000000 : ℝ)^6285 := by
    have hnat : (538594683 : ℕ)^8333*50000000000000^6285 ≤ 22012147209537^6285*1000000000^8333 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      538594683 1000000000 22012147209537 50000000000000 8333 6285 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8333/2048 : ℝ)) 8333 6285 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-2242807763/10000000000 : ℝ), (5216356121/10000000000 : ℝ), (538594683/1000000000 : ℝ)] ![(13779842617937/100000000000000 : ℝ), (21097931479823/50000000000000 : ℝ), (22012147209537/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-2242807763/10000000000 : ℝ)|^8333 ≤ (13779842617937/100000000000000 : ℝ)^6285
        have hw : |(-2242807763/10000000000 : ℝ)|=(2242807763/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5216356121/10000000000 : ℝ)|^8333 ≤ (21097931479823/50000000000000 : ℝ)^6285
        have hw : |(5216356121/10000000000 : ℝ)|=(5216356121/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(538594683/1000000000 : ℝ)|^8333 ≤ (22012147209537/50000000000000 : ℝ)^6285
        have hw : |(538594683/1000000000 : ℝ)|=(538594683/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1140_box_9 (p : ℝ) (hpa : (2083/512 : ℝ) ≤ p) (hpb : p ≤ (8333/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (2644586479/5000000000 : ℝ)*x 0 + (-429206447/2000000000 : ℝ)*x 1 + (1346486933/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2644586479/5000000000 : ℝ)^8333 ≤ (42978596776473/100000000000000 : ℝ)^6285 := by
    have hnat : (2644586479 : ℕ)^8333*100000000000000^6285 ≤ 42978596776473^6285*5000000000^8333 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2644586479 5000000000 42978596776473 100000000000000 8333 6285 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (429206447/2000000000 : ℝ)^8333 ≤ (12997099016113/100000000000000 : ℝ)^6285 := by
    have hnat : (429206447 : ℕ)^8333*100000000000000^6285 ≤ 12997099016113^6285*2000000000^8333 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      429206447 2000000000 12997099016113 100000000000000 8333 6285 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1346486933/2500000000 : ℝ)^8333 ≤ (44024304194439/100000000000000 : ℝ)^6285 := by
    have hnat : (1346486933 : ℕ)^8333*100000000000000^6285 ≤ 44024304194439^6285*2500000000^8333 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1346486933 2500000000 44024304194439 100000000000000 8333 6285 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8333/2048 : ℝ)) 8333 6285 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2644586479/5000000000 : ℝ), (-429206447/2000000000 : ℝ), (1346486933/2500000000 : ℝ)] ![(42978596776473/100000000000000 : ℝ), (12997099016113/100000000000000 : ℝ), (44024304194439/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2644586479/5000000000 : ℝ)|^8333 ≤ (42978596776473/100000000000000 : ℝ)^6285
        have hw : |(2644586479/5000000000 : ℝ)|=(2644586479/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-429206447/2000000000 : ℝ)|^8333 ≤ (12997099016113/100000000000000 : ℝ)^6285
        have hw : |(-429206447/2000000000 : ℝ)|=(429206447/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1346486933/2500000000 : ℝ)|^8333 ≤ (44024304194439/100000000000000 : ℝ)^6285
        have hw : |(1346486933/2500000000 : ℝ)|=(1346486933/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1140_box_10 (p : ℝ) (hpa : (2083/512 : ℝ) ≤ p) (hpb : p ≤ (8333/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (2644586329/5000000000 : ℝ)*x 0 + (168310833/312500000 : ℝ)*x 1 + (-214603409/1000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2644586329/5000000000 : ℝ)^8333 ≤ (8595718708879/20000000000000 : ℝ)^6285 := by
    have hnat : (2644586329 : ℕ)^8333*20000000000000^6285 ≤ 8595718708879^6285*5000000000^8333 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2644586329 5000000000 8595718708879 20000000000000 8333 6285 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (168310833/312500000 : ℝ)^8333 ≤ (44024292533361/100000000000000 : ℝ)^6285 := by
    have hnat : (168310833 : ℕ)^8333*100000000000000^6285 ≤ 44024292533361^6285*312500000^8333 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      168310833 312500000 44024292533361 100000000000000 8333 6285 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (214603409/1000000000 : ℝ)^8333 ≤ (1624639238931/12500000000000 : ℝ)^6285 := by
    have hnat : (214603409 : ℕ)^8333*12500000000000^6285 ≤ 1624639238931^6285*1000000000^8333 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      214603409 1000000000 1624639238931 12500000000000 8333 6285 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8333/2048 : ℝ)) 8333 6285 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2644586329/5000000000 : ℝ), (168310833/312500000 : ℝ), (-214603409/1000000000 : ℝ)] ![(8595718708879/20000000000000 : ℝ), (44024292533361/100000000000000 : ℝ), (1624639238931/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2644586329/5000000000 : ℝ)|^8333 ≤ (8595718708879/20000000000000 : ℝ)^6285
        have hw : |(2644586329/5000000000 : ℝ)|=(2644586329/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(168310833/312500000 : ℝ)|^8333 ≤ (44024292533361/100000000000000 : ℝ)^6285
        have hw : |(168310833/312500000 : ℝ)|=(168310833/312500000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-214603409/1000000000 : ℝ)|^8333 ≤ (1624639238931/12500000000000 : ℝ)^6285
        have hw : |(-214603409/1000000000 : ℝ)|=(214603409/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1140_box_11 (p : ℝ) (hpa : (2083/512 : ℝ) ≤ p) (hpb : p ≤ (8333/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (898799327/2000000000 : ℝ)*x 0 + (2151202849/5000000000 : ℝ)*x 1 + (4302407391/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (898799327/2000000000 : ℝ)^8333 ≤ (34629108578499/100000000000000 : ℝ)^6285 := by
    have hnat : (898799327 : ℕ)^8333*100000000000000^6285 ≤ 34629108578499^6285*2000000000^8333 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      898799327 2000000000 34629108578499 100000000000000 8333 6285 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2151202849/5000000000 : ℝ)^8333 ≤ (16342718584873/50000000000000 : ℝ)^6285 := by
    have hnat : (2151202849 : ℕ)^8333*50000000000000^6285 ≤ 16342718584873^6285*5000000000^8333 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2151202849 5000000000 16342718584873 50000000000000 8333 6285 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4302407391/10000000000 : ℝ)^8333 ≤ (32685454222559/100000000000000 : ℝ)^6285 := by
    have hnat : (4302407391 : ℕ)^8333*100000000000000^6285 ≤ 32685454222559^6285*10000000000^8333 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4302407391 10000000000 32685454222559 100000000000000 8333 6285 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8333/2048 : ℝ)) 8333 6285 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(898799327/2000000000 : ℝ), (2151202849/5000000000 : ℝ), (4302407391/10000000000 : ℝ)] ![(34629108578499/100000000000000 : ℝ), (16342718584873/50000000000000 : ℝ), (32685454222559/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(898799327/2000000000 : ℝ)|^8333 ≤ (34629108578499/100000000000000 : ℝ)^6285
        have hw : |(898799327/2000000000 : ℝ)|=(898799327/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2151202849/5000000000 : ℝ)|^8333 ≤ (16342718584873/50000000000000 : ℝ)^6285
        have hw : |(2151202849/5000000000 : ℝ)|=(2151202849/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4302407391/10000000000 : ℝ)|^8333 ≤ (32685454222559/100000000000000 : ℝ)^6285
        have hw : |(4302407391/10000000000 : ℝ)|=(4302407391/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1140_box_12 (p : ℝ) (hpa : (2083/512 : ℝ) ≤ p) (hpb : p ≤ (8333/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (-1047296611/5000000000 : ℝ)*x 0 + (5439817237/10000000000 : ℝ)*x 1 + (659134549/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1047296611/5000000000 : ℝ)^8333 ≤ (6292837191239/50000000000000 : ℝ)^6285 := by
    have hnat : (1047296611 : ℕ)^8333*50000000000000^6285 ≤ 6292837191239^6285*5000000000^8333 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1047296611 5000000000 6292837191239 50000000000000 8333 6285 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5439817237/10000000000 : ℝ)^8333 ≤ (44609060630799/100000000000000 : ℝ)^6285 := by
    have hnat : (5439817237 : ℕ)^8333*100000000000000^6285 ≤ 44609060630799^6285*10000000000^8333 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5439817237 10000000000 44609060630799 100000000000000 8333 6285 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (659134549/1250000000 : ℝ)^8333 ≤ (42805264972607/100000000000000 : ℝ)^6285 := by
    have hnat : (659134549 : ℕ)^8333*100000000000000^6285 ≤ 42805264972607^6285*1250000000^8333 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      659134549 1250000000 42805264972607 100000000000000 8333 6285 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8333/2048 : ℝ)) 8333 6285 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1047296611/5000000000 : ℝ), (5439817237/10000000000 : ℝ), (659134549/1250000000 : ℝ)] ![(6292837191239/50000000000000 : ℝ), (44609060630799/100000000000000 : ℝ), (42805264972607/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1047296611/5000000000 : ℝ)|^8333 ≤ (6292837191239/50000000000000 : ℝ)^6285
        have hw : |(-1047296611/5000000000 : ℝ)|=(1047296611/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5439817237/10000000000 : ℝ)|^8333 ≤ (44609060630799/100000000000000 : ℝ)^6285
        have hw : |(5439817237/10000000000 : ℝ)|=(5439817237/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(659134549/1250000000 : ℝ)|^8333 ≤ (42805264972607/100000000000000 : ℝ)^6285
        have hw : |(659134549/1250000000 : ℝ)|=(659134549/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1140_box_13 (p : ℝ) (hpa : (2083/512 : ℝ) ≤ p) (hpb : p ≤ (8333/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (5368920209/10000000000 : ℝ)*x 0 + (-438087589/2000000000 : ℝ)*x 1 + (1318269203/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5368920209/10000000000 : ℝ)^8333 ≤ (5479983082171/12500000000000 : ℝ)^6285 := by
    have hnat : (5368920209 : ℕ)^8333*12500000000000^6285 ≤ 5479983082171^6285*10000000000^8333 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5368920209 10000000000 5479983082171 12500000000000 8333 6285 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (438087589/2000000000 : ℝ)^8333 ≤ (2670973165711/20000000000000 : ℝ)^6285 := by
    have hnat : (438087589 : ℕ)^8333*20000000000000^6285 ≤ 2670973165711^6285*2000000000^8333 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      438087589 2000000000 2670973165711 20000000000000 8333 6285 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1318269203/2500000000 : ℝ)^8333 ≤ (1712210779721/4000000000000 : ℝ)^6285 := by
    have hnat : (1318269203 : ℕ)^8333*4000000000000^6285 ≤ 1712210779721^6285*2500000000^8333 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1318269203 2500000000 1712210779721 4000000000000 8333 6285 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8333/2048 : ℝ)) 8333 6285 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5368920209/10000000000 : ℝ), (-438087589/2000000000 : ℝ), (1318269203/2500000000 : ℝ)] ![(5479983082171/12500000000000 : ℝ), (2670973165711/20000000000000 : ℝ), (1712210779721/4000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5368920209/10000000000 : ℝ)|^8333 ≤ (5479983082171/12500000000000 : ℝ)^6285
        have hw : |(5368920209/10000000000 : ℝ)|=(5368920209/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-438087589/2000000000 : ℝ)|^8333 ≤ (2670973165711/20000000000000 : ℝ)^6285
        have hw : |(-438087589/2000000000 : ℝ)|=(438087589/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1318269203/2500000000 : ℝ)|^8333 ≤ (1712210779721/4000000000000 : ℝ)^6285
        have hw : |(1318269203/2500000000 : ℝ)|=(1318269203/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1140_box_14 (p : ℝ) (hpa : (2083/512 : ℝ) ≤ p) (hpb : p ≤ (8333/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (2684460209/5000000000 : ℝ)*x 0 + (5273076647/10000000000 : ℝ)*x 1 + (-438087577/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2684460209/5000000000 : ℝ)^8333 ≤ (5479983365007/12500000000000 : ℝ)^6285 := by
    have hnat : (2684460209 : ℕ)^8333*12500000000000^6285 ≤ 5479983365007^6285*5000000000^8333 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2684460209 5000000000 5479983365007 12500000000000 8333 6285 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5273076647/10000000000 : ℝ)^8333 ≤ (42805267717147/100000000000000 : ℝ)^6285 := by
    have hnat : (5273076647 : ℕ)^8333*100000000000000^6285 ≤ 42805267717147^6285*10000000000^8333 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5273076647 10000000000 42805267717147 100000000000000 8333 6285 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (438087577/2000000000 : ℝ)^8333 ≤ (13354865343539/100000000000000 : ℝ)^6285 := by
    have hnat : (438087577 : ℕ)^8333*100000000000000^6285 ≤ 13354865343539^6285*2000000000^8333 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      438087577 2000000000 13354865343539 100000000000000 8333 6285 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8333/2048 : ℝ)) 8333 6285 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2684460209/5000000000 : ℝ), (5273076647/10000000000 : ℝ), (-438087577/2000000000 : ℝ)] ![(5479983365007/12500000000000 : ℝ), (42805267717147/100000000000000 : ℝ), (13354865343539/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2684460209/5000000000 : ℝ)|^8333 ≤ (5479983365007/12500000000000 : ℝ)^6285
        have hw : |(2684460209/5000000000 : ℝ)|=(2684460209/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5273076647/10000000000 : ℝ)|^8333 ≤ (42805267717147/100000000000000 : ℝ)^6285
        have hw : |(5273076647/10000000000 : ℝ)|=(5273076647/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-438087577/2000000000 : ℝ)|^8333 ≤ (13354865343539/100000000000000 : ℝ)^6285
        have hw : |(-438087577/2000000000 : ℝ)|=(438087577/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1140_box_15 (p : ℝ) (hpa : (2083/512 : ℝ) ≤ p) (hpb : p ≤ (8333/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (66228251/156250000 : ℝ)*x 0 + (1107524579/2500000000 : ℝ)*x 1 + (4430098297/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (66228251/156250000 : ℝ)^8333 ≤ (8011097649911/25000000000000 : ℝ)^6285 := by
    have hnat : (66228251 : ℕ)^8333*25000000000000^6285 ≤ 8011097649911^6285*156250000^8333 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      66228251 156250000 8011097649911 25000000000000 8333 6285 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1107524579/2500000000 : ℝ)^8333 ≤ (33977804787133/100000000000000 : ℝ)^6285 := by
    have hnat : (1107524579 : ℕ)^8333*100000000000000^6285 ≤ 33977804787133^6285*2500000000^8333 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1107524579 2500000000 33977804787133 100000000000000 8333 6285 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4430098297/10000000000 : ℝ)^8333 ≤ (33977804593923/100000000000000 : ℝ)^6285 := by
    have hnat : (4430098297 : ℕ)^8333*100000000000000^6285 ≤ 33977804593923^6285*10000000000^8333 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4430098297 10000000000 33977804593923 100000000000000 8333 6285 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8333/2048 : ℝ)) 8333 6285 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(66228251/156250000 : ℝ), (1107524579/2500000000 : ℝ), (4430098297/10000000000 : ℝ)] ![(8011097649911/25000000000000 : ℝ), (33977804787133/100000000000000 : ℝ), (33977804593923/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(66228251/156250000 : ℝ)|^8333 ≤ (8011097649911/25000000000000 : ℝ)^6285
        have hw : |(66228251/156250000 : ℝ)|=(66228251/156250000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1107524579/2500000000 : ℝ)|^8333 ≤ (33977804787133/100000000000000 : ℝ)^6285
        have hw : |(1107524579/2500000000 : ℝ)|=(1107524579/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4430098297/10000000000 : ℝ)|^8333 ≤ (33977804593923/100000000000000 : ℝ)^6285
        have hw : |(4430098297/10000000000 : ℝ)|=(4430098297/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1140_box (p A d : ℝ) (hA : A ≤ 3) (hpa : (2083/512 : ℝ) ≤ p) (hpb : p ≤ (8333/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (149434687/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (14047/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11351/100000 : ℝ)*pair X i i ≤ pair X i h) :
    -(62231/100000 : ℝ) ≤ X 0 0 ∧ X 0 0 ≤ -(59297/100000 : ℝ) ∧ (39901/50000 : ℝ) ≤ X 0 1 ∧ X 0 1 ≤ (1039/1250 : ℝ) := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (14047/100000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (11351/100000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (14047/100000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (11351/100000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (14047/100000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (11351/100000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (14047/100000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (11351/100000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (14047/100000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (11351/100000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (14047/100000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (11351/100000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hlower 2 1 (by decide)
  have fm0 := f.main 0
  simp only [pair0,pair1,pair2,Pi.add_apply] at fm0
  have fx01 := abs_le.mp (f.maximal 0 1)
  simp only [pair0,pair1,pair2,Pi.add_apply] at fx01
  have fx02 := abs_le.mp (f.maximal 0 2)
  simp only [pair0,pair1,pair2,Pi.add_apply] at fx02
  have fm1 := f.main 1
  simp only [pair0,pair1,pair2,Pi.add_apply] at fm1
  have fx10 := abs_le.mp (f.maximal 1 0)
  simp only [pair0,pair1,pair2,Pi.add_apply] at fx10
  have fx12 := abs_le.mp (f.maximal 1 2)
  simp only [pair0,pair1,pair2,Pi.add_apply] at fx12
  have fm2 := f.main 2
  simp only [pair0,pair1,pair2,Pi.add_apply] at fm2
  have fx20 := abs_le.mp (f.maximal 2 0)
  simp only [pair0,pair1,pair2,Pi.add_apply] at fx20
  have fx21 := abs_le.mp (f.maximal 2 1)
  simp only [pair0,pair1,pair2,Pi.add_apply] at fx21
  have base65 : ((1 : ℝ)*X 0 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 0).2]
  have base66 : ((-1 : ℝ)*X 0 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 0).1]
  have base67 : ((1 : ℝ)*X 0 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 1).2]
  have base68 : ((-1 : ℝ)*X 0 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 1).1]
  have base69 : ((1 : ℝ)*X 0 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 2).2]
  have base70 : ((-1 : ℝ)*X 0 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 2).1]
  have base71 : ((1 : ℝ)*X 1 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 0).2]
  have base72 : ((-1 : ℝ)*X 1 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 0).1]
  have base73 : ((1 : ℝ)*X 1 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 1).2]
  have base74 : ((-1 : ℝ)*X 1 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 1).1]
  have base75 : ((1 : ℝ)*X 1 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 2).2]
  have base76 : ((-1 : ℝ)*X 1 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 2).1]
  have base77 : ((1 : ℝ)*X 2 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 0).2]
  have base78 : ((-1 : ℝ)*X 2 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 0).1]
  have base79 : ((1 : ℝ)*X 2 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 1).2]
  have base80 : ((-1 : ℝ)*X 2 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 1).1]
  have base81 : ((1 : ℝ)*X 2 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 2).2]
  have base82 : ((-1 : ℝ)*X 2 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 2).1]
  have base83 : ((1 : ℝ)*N 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 0).2]
  have base84 : ((-1 : ℝ)*N 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 0).1]
  have base85 : ((1 : ℝ)*N 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 1).2]
  have base86 : ((-1 : ℝ)*N 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 1).1]
  have base87 : ((1 : ℝ)*N 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 2).2]
  have base88 : ((-1 : ℝ)*N 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 2).1]
  have base89 : ((1 : ℝ)*P 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 0).2]
  have base90 : ((-1 : ℝ)*P 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 0).1]
  have base91 : ((1 : ℝ)*P 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 1).2]
  have base92 : ((-1 : ℝ)*P 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 1).1]
  have base93 : ((1 : ℝ)*P 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 2).2]
  have base94 : ((-1 : ℝ)*P 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 2).1]
  have base95 : ((1 : ℝ)*T) ≤ (3 : ℝ) := by
    linarith only [bounds.2.2.2.2]
  have base96 : ((-1 : ℝ)*T) ≤ (3 : ℝ) := by
    linarith only [bounds.2.2.2.1]
  have hpowlo : (11351/100000 : ℝ) ^ (2083/512 : ℝ) ≤ (3576672920954531/25000000000000000000 : ℝ) := by
    have hpowers : (11351/100000 : ℝ)^2083 ≤ (3576672920954531/25000000000000000000 : ℝ)^512 := by
      have hnat : (11351 : ℕ)^2083*25000000000000000000^512 ≤ 3576672920954531^512*100000^2083 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        11351 100000 3576672920954531 25000000000000000000 2083 512 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (11351/100000 : ℝ)) (X := (3576672920954531/25000000000000000000 : ℝ)) (by norm_num) (by norm_num) 2083 512 (by norm_num) hpowers
    exact h
  have hpowhi : (14047/100000 : ℝ) ^ (2083/512 : ℝ) ≤ (34045810391814653/100000000000000000000 : ℝ) := by
    have hpowers : (14047/100000 : ℝ)^2083 ≤ (34045810391814653/100000000000000000000 : ℝ)^512 := by
      have hnat : (14047 : ℕ)^2083*100000000000000000000^512 ≤ 34045810391814653^512*100000^2083 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        14047 100000 34045810391814653 100000000000000000000 2083 512 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (14047/100000 : ℝ)) (X := (34045810391814653/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 2083 512 (by norm_num) hpowers
    exact h
  have hcorner00 : (12503576672920954531/12500000000000000000 : ℝ) ≤ (1250087904895529/1250000000000000 : ℝ) ^ (2083/512 : ℝ) := by
    have hpowers : (12503576672920954531/12500000000000000000 : ℝ)^512 ≤ (1250087904895529/1250000000000000 : ℝ)^2083 := by
      have hnat : (12503576672920954531 : ℕ)^512*1250000000000000^2083 ≤ 1250087904895529^2083*12500000000000000000^512 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        12503576672920954531 12500000000000000000 1250087904895529 1250000000000000 512 2083 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (1250087904895529/1250000000000000 : ℝ)) (X := (12503576672920954531/12500000000000000000 : ℝ)) (by norm_num) 2083 512 (by norm_num) hpowers
    exact h
  have hcorner10 : (100048352502075632777/100000000000000000000 : ℝ) ≤ (10001188284604177/10000000000000000 : ℝ) ^ (2083/512 : ℝ) := by
    have hpowers : (100048352502075632777/100000000000000000000 : ℝ)^512 ≤ (10001188284604177/10000000000000000 : ℝ)^2083 := by
      have hnat : (100048352502075632777 : ℕ)^512*10000000000000000^2083 ≤ 10001188284604177^2083*100000000000000000000^512 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        100048352502075632777 100000000000000000000 10001188284604177 10000000000000000 512 2083 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10001188284604177/10000000000000000 : ℝ)) (X := (100048352502075632777/100000000000000000000 : ℝ)) (by norm_num) 2083 512 (by norm_num) hpowers
    exact h
  have hcorner11 : (50034045810391814653/50000000000000000000 : ℝ) ≤ (5000836665022061/5000000000000000 : ℝ) ^ (2083/512 : ℝ) := by
    have hpowers : (50034045810391814653/50000000000000000000 : ℝ)^512 ≤ (5000836665022061/5000000000000000 : ℝ)^2083 := by
      have hnat : (50034045810391814653 : ℕ)^512*5000000000000000^2083 ≤ 5000836665022061^2083*50000000000000000000^512 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50034045810391814653 50000000000000000000 5000836665022061 5000000000000000 512 2083 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5000836665022061/5000000000000000 : ℝ)) (X := (50034045810391814653/50000000000000000000 : ℝ)) (by norm_num) 2083 512 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(3576672920954531/25000000000000000000 : ℝ) ≤ ((13475442215604569041/13480000000000000000 : ℝ)+2*(97009087989/53920000000000 : ℝ)*(11351/100000 : ℝ))^(2083/512 : ℝ) := by
    rw [show (13475442215604569041/13480000000000000000 : ℝ)+2*(97009087989/53920000000000 : ℝ)*(11351/100000 : ℝ)=(1250087904895529/1250000000000000 : ℝ) by norm_num, show 1+2*(3576672920954531/25000000000000000000 : ℝ)=(12503576672920954531/12500000000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(34045810391814653/100000000000000000000 : ℝ)+(3576672920954531/25000000000000000000 : ℝ) ≤ ((13475442215604569041/13480000000000000000 : ℝ)+(97009087989/53920000000000 : ℝ)*((14047/100000 : ℝ)+(11351/100000 : ℝ)))^(2083/512 : ℝ) := by
    rw [show (13475442215604569041/13480000000000000000 : ℝ)+(97009087989/53920000000000 : ℝ)*((14047/100000 : ℝ)+(11351/100000 : ℝ))=(10001188284604177/10000000000000000 : ℝ) by norm_num, show 1+(34045810391814653/100000000000000000000 : ℝ)+(3576672920954531/25000000000000000000 : ℝ)=(100048352502075632777/100000000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(34045810391814653/100000000000000000000 : ℝ) ≤ ((13475442215604569041/13480000000000000000 : ℝ)+2*(97009087989/53920000000000 : ℝ)*(14047/100000 : ℝ))^(2083/512 : ℝ) := by
    rw [show (13475442215604569041/13480000000000000000 : ℝ)+2*(97009087989/53920000000000 : ℝ)*(14047/100000 : ℝ)=(5000836665022061/5000000000000000 : ℝ) by norm_num, show 1+2*(34045810391814653/100000000000000000000 : ℝ)=(50034045810391814653/50000000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (13475442215604569041/13480000000000000000 : ℝ)*(X 1 0+X 2 0)+(97009087989/53920000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (2083/512 : ℝ)) (lo := (11351/100000 : ℝ)) (hi := (14047/100000 : ℝ)) (c := (13475442215604569041/13480000000000000000 : ℝ)) (alpha := (97009087989/53920000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (13475442215604569041/13480000000000000000 : ℝ)*(X 0 1+X 2 1)+(97009087989/53920000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (2083/512 : ℝ)) (lo := (11351/100000 : ℝ)) (hi := (14047/100000 : ℝ)) (c := (13475442215604569041/13480000000000000000 : ℝ)) (alpha := (97009087989/53920000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (13475442215604569041/13480000000000000000 : ℝ)*(X 0 2+X 1 2)+(97009087989/53920000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (2083/512 : ℝ)) (lo := (11351/100000 : ℝ)) (hi := (14047/100000 : ℝ)) (c := (13475442215604569041/13480000000000000000 : ℝ)) (alpha := (97009087989/53920000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-1020443303/5000000000 : ℝ)*X 0 0+(5376338357/10000000000 : ℝ)*X 0 1+(168010573/312500000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1140_box_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((529596479/1000000000 : ℝ)*X 1 0+(-2149882069/10000000000 : ℝ)*X 1 1+(2688169197/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1140_box_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((661995651/1250000000 : ℝ)*X 2 0+(2688169129/5000000000 : ℝ)*X 2 1+(-2149881691/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1140_box_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((17470801/39062500 : ℝ)*X 0 0+(4313283019/10000000000 : ℝ)*X 0 1+(4313282727/10000000000 : ℝ)*X 0 2+(17470801/39062500 : ℝ)*X 1 0+(4313283019/10000000000 : ℝ)*X 1 1+(4313282727/10000000000 : ℝ)*X 1 2+(17470801/39062500 : ℝ)*X 2 0+(4313283019/10000000000 : ℝ)*X 2 1+(4313282727/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1140_box_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-574048541/2500000000 : ℝ)*X 0 0+(1320278483/2500000000 : ℝ)*X 0 1+(1056222839/2000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1140_box_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((1340811007/2500000000 : ℝ)*X 1 0+(-1093667139/5000000000 : ℝ)*X 1 1+(1056222787/2000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1140_box_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((41900343/78125000 : ℝ)*X 2 0+(1320278491/2500000000 : ℝ)*X 2 1+(-2187334407/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1140_box_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((4257029209/10000000000 : ℝ)*X 0 0+(4421009937/10000000000 : ℝ)*X 0 1+(884201989/2000000000 : ℝ)*X 0 2+(4257029209/10000000000 : ℝ)*X 1 0+(4421009937/10000000000 : ℝ)*X 1 1+(884201989/2000000000 : ℝ)*X 1 2+(4257029209/10000000000 : ℝ)*X 2 0+(4421009937/10000000000 : ℝ)*X 2 1+(884201989/2000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1140_box_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp8 : ((-2242807763/10000000000 : ℝ)*X 0 0+(5216356121/10000000000 : ℝ)*X 0 1+(538594683/1000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1140_box_8 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp9 : ((2644586479/5000000000 : ℝ)*X 1 0+(-429206447/2000000000 : ℝ)*X 1 1+(1346486933/2500000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1140_box_9 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp10 : ((2644586329/5000000000 : ℝ)*X 2 0+(168310833/312500000 : ℝ)*X 2 1+(-214603409/1000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1140_box_10 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp11 : ((898799327/2000000000 : ℝ)*X 0 0+(2151202849/5000000000 : ℝ)*X 0 1+(4302407391/10000000000 : ℝ)*X 0 2+(898799327/2000000000 : ℝ)*X 1 0+(2151202849/5000000000 : ℝ)*X 1 1+(4302407391/10000000000 : ℝ)*X 1 2+(898799327/2000000000 : ℝ)*X 2 0+(2151202849/5000000000 : ℝ)*X 2 1+(4302407391/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1140_box_11 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp12 : ((-1047296611/5000000000 : ℝ)*X 0 0+(5439817237/10000000000 : ℝ)*X 0 1+(659134549/1250000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1140_box_12 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp13 : ((5368920209/10000000000 : ℝ)*X 1 0+(-438087589/2000000000 : ℝ)*X 1 1+(1318269203/2500000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1140_box_13 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp14 : ((2684460209/5000000000 : ℝ)*X 2 0+(5273076647/10000000000 : ℝ)*X 2 1+(-438087577/2000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1140_box_14 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp15 : ((66228251/156250000 : ℝ)*X 0 0+(1107524579/2500000000 : ℝ)*X 0 1+(4430098297/10000000000 : ℝ)*X 0 2+(66228251/156250000 : ℝ)*X 1 0+(1107524579/2500000000 : ℝ)*X 1 1+(4430098297/10000000000 : ℝ)*X 1 2+(66228251/156250000 : ℝ)*X 2 0+(1107524579/2500000000 : ℝ)*X 2 1+(4430098297/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1140_box_15 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  refine ⟨?_,?_,?_,?_⟩
  ·
    have hcertificate_margin : (-62231/100000 : ℝ) ≤ (-209709663910536279361229447871687/337000000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (41511443/50000000000000 : ℝ)*(upper1) + (59576131/50000000000000 : ℝ)*(lower4) + (4776531/10000000000000 : ℝ)*(upper5) + (1959386130197469/50000000000000 : ℝ)*(major0) + (1959386130197469/50000000000000 : ℝ)*(major1) + (1959386130197469/50000000000000 : ℝ)*(major2) + (5076958281/100000000000000 : ℝ)*(sp1) + (13137089317/100000000000000 : ℝ)*(sp2) + (662086793/12500000000000 : ℝ)*(sp3) + (5235883376463357/100000000000000 : ℝ)*(sp4) + (5235884227960109/100000000000000 : ℝ)*(sp5) + (5235876167829073/100000000000000 : ℝ)*(sp6) + (1311196357408077/50000000000000 : ℝ)*(sp7) + (2964227517/50000000000000 : ℝ)*(sp12) + (2622398011510499/100000000000000 : ℝ)*(f.failure) + (5235889304918391/100000000000000 : ℝ)*(f.sum) + (1709694866649/1348000000000000000000000000 : ℝ)*base65 + (6771173631750207229/674000000000000000000000000000000 : ℝ)*base67 + (8608953651179792771/674000000000000000000000000000000 : ℝ)*base70 + (4856843193326207229/674000000000000000000000000000000 : ℝ)*base71 + (10808304231077/1348000000000000000000000000 : ℝ)*base73 + (5084978139543792771/674000000000000000000000000000000 : ℝ)*base76 + (10107101744162207229/674000000000000000000000000000000 : ℝ)*base77 + (6459209782326207229/674000000000000000000000000000000 : ℝ)*base79 + (858378264561/1348000000000000000000000000 : ℝ)*base81 + (1/100000000000000 : ℝ)*base86 + (1/100000000000000 : ℝ)*base88 + (15278813/10000000000000000000000 : ℝ)*base89 + (15278813/10000000000000000000000 : ℝ)*base91 + (15278813/10000000000000000000000 : ℝ)*base93 + (1/100000000000000 : ℝ)*base96 + hcertificate_margin
  ·
    have hcertificate_margin : (59297/100000 : ℝ) ≤ (49959739900427497282808997520533/84250000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (7274127/100000000000000 : ℝ)*(upper0) + (66026333/100000000000000 : ℝ)*(lower1) + (307275331/100000000000000 : ℝ)*(upper4) + (497861323582329/12500000000000 : ℝ)*(major0) + (497861323582329/12500000000000 : ℝ)*(major1) + (497861323582329/12500000000000 : ℝ)*(major2) + (165021926681313/3125000000000 : ℝ)*(sp0) + (660083102146613/12500000000000 : ℝ)*(sp1) + (2640350541822643/50000000000000 : ℝ)*(sp2) + (166580947738343/6250000000000 : ℝ)*(sp3) + (4179131623/50000000000000 : ℝ)*(sp6) + (10106748381/100000000000000 : ℝ)*(sp7) + (1947026629/25000000000000 : ℝ)*(sp8) + (11156183907/25000000000000 : ℝ)*(sp9) + (2665305270561869/100000000000000 : ℝ)*(f.failure) + (1320177360477133/25000000000000 : ℝ)*(f.sum) + (80828059899/16850000000000000000000000 : ℝ)*base66 + (1985770481658826489/168500000000000000000000000000000 : ℝ)*base67 + (865099550548826489/168500000000000000000000000000000 : ℝ)*base69 + (1163342315564826489/168500000000000000000000000000000 : ℝ)*base71 + (82469218741/3370000000000000000000000 : ℝ)*base74 + (939609962847173511/168500000000000000000000000000000 : ℝ)*base76 + (1809849166736826489/168500000000000000000000000000000 : ℝ)*base77 + (241868061445173511/168500000000000000000000000000000 : ℝ)*base80 + (41553616861/16850000000000000000000000 : ℝ)*base82 + (8150003/10000000000000000000000 : ℝ)*base89 + (8150003/10000000000000000000000 : ℝ)*base91 + (8150003/10000000000000000000000 : ℝ)*base93 + hcertificate_margin
  ·
    have hcertificate_margin : (39901/50000 : ℝ) ≤ (537882436919406828350212656542877/674000000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (209951511/100000000000000 : ℝ)*(upper0) + (956967441/100000000000000 : ℝ)*(upper2) + (30731969/10000000000000 : ℝ)*(lower3) + (41546123/6250000000000 : ℝ)*(lower5) + (2225377457509739/50000000000000 : ℝ)*(major0) + (2225377457509739/50000000000000 : ℝ)*(major1) + (4450754915019479/100000000000000 : ℝ)*(major2) + (287136090023/25000000000000 : ℝ)*(sp1) + (7683054809/2000000000000 : ℝ)*(sp3) + (25229727793/100000000000000 : ℝ)*(sp4) + (2948244158213607/50000000000000 : ℝ)*(sp8) + (1179073000358983/20000000000000 : ℝ)*(sp9) + (5896513546155007/100000000000000 : ℝ)*(sp10) + (1489005312927843/50000000000000 : ℝ)*(sp11) + (372299347324517/12500000000000 : ℝ)*(f.failure) + (5896513546155007/100000000000000 : ℝ)*(f.sum) + (23117700627119/5392000000000000000000000000 : ℝ)*base66 + (6675410120180234701/674000000000000000000000000000000 : ℝ)*base68 + (11300188229762849639/1348000000000000000000000000000000 : ℝ)*base69 + (1504864043931765299/674000000000000000000000000000000 : ℝ)*base71 + (47715856503487/5392000000000000000000000000 : ℝ)*base74 + (12126509839758849639/1348000000000000000000000000000000 : ℝ)*base75 + (3805663278010859701/674000000000000000000000000000000 : ℝ)*base78 + (20726631133406859701/674000000000000000000000000000000 : ℝ)*base80 + (5777901455263/1348000000000000000000000000 : ℝ)*base81 + (10321179/1250000000000000000000 : ℝ)*base89 + (10321179/1250000000000000000000 : ℝ)*base91 + (2178821/1250000000000000000000 : ℝ)*base94 + hcertificate_margin
  ·
    have hcertificate_margin : (-1039/1250 : ℝ) ≤ (-11204240496285692705476084119243/13480000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (8891247/12500000000000 : ℝ)*(lower2) + (19761113/50000000000000 : ℝ)*(upper3) + (49722233/50000000000000 : ℝ)*(upper5) + (89714784646441/2000000000000 : ℝ)*(major0) + (89714784646441/2000000000000 : ℝ)*(major1) + (89714784646441/2000000000000 : ℝ)*(major2) + (1707116193/10000000000000 : ℝ)*(sp4) + (95507969811/100000000000000 : ℝ)*(sp6) + (131751175151/50000000000000 : ℝ)*(sp7) + (4399872261/25000000000000 : ℝ)*(sp8) + (239893749741357/4000000000000 : ℝ)*(sp12) + (2998689207092449/50000000000000 : ℝ)*(sp13) + (5997282906215087/100000000000000 : ℝ)*(sp14) + (1500771192571119/50000000000000 : ℝ)*(sp15) + (150090294374627/5000000000000 : ℝ)*(f.failure) + (2998689207092449/50000000000000 : ℝ)*(f.sum) + (5987734796741/1348000000000000000000000000 : ℝ)*base65 + (19696472230676919/26960000000000000000000000000000 : ℝ)*base68 + (52051520193476919/26960000000000000000000000000000 : ℝ)*base70 + (298597398063963081/26960000000000000000000000000000 : ℝ)*base71 + (5243761658331/1348000000000000000000000000 : ℝ)*base74 + (79037174132763081/26960000000000000000000000000000 : ℝ)*base75 + (276465264701083081/26960000000000000000000000000000 : ℝ)*base77 + (223504247672683081/26960000000000000000000000000000 : ℝ)*base79 + (7312458751333/1348000000000000000000000000 : ℝ)*base81 + (1/100000000000000 : ℝ)*base83 + (3513251/500000000000000000000 : ℝ)*base90 + (3513251/500000000000000000000 : ℝ)*base92 + (3513251/500000000000000000000 : ℝ)*base94 + hcertificate_margin
theorem rectangle_w1140_box (p A d : ℝ) (hA : A ≤ 3) (hpa : (2083/512 : ℝ) ≤ p) (hpb : p ≤ (8333/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (149434687/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (14047/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11351/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(62231/100000 : ℝ) ≤ X j i ∧ X j i ≤ -(59297/100000 : ℝ) else (39901/50000 : ℝ) ≤ X j i ∧ X j i ≤ (1039/1250 : ℝ) := by
  exact frame_box_of_interval_base (base_rectangle_w1140_box p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
theorem rectangle_block_w1140_b3 (p A d : ℝ) (hA : A ≤ 3) (hpa : (2083/512 : ℝ) ≤ p) (hpb : p ≤ (8333/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (149434687/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (14047/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11351/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(62231/100000 : ℝ) ≤ X j i ∧ X j i ≤ -(59297/100000 : ℝ) else (39901/50000 : ℝ) ≤ X j i ∧ X j i ≤ (1039/1250 : ℝ) := by
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have h0 := rectangle_w1140_box p A d hA hpa hpb X hX hsign hratio hlower
  exact h0
end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem solution (p A d : ℝ) (hA : A ≤ 3) (hpa : (2083/512 : ℝ) ≤ p) (hpb : p ≤ (8333/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (149434687/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (14047/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11351/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(62231/100000 : ℝ) ≤ X j i ∧ X j i ≤ -(59297/100000 : ℝ) else (39901/50000 : ℝ) ≤ X j i ∧ X j i ≤ (1039/1250 : ℝ) := by
  exact HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1140_b3 p A d hA hpa hpb X hX hsign hratio hlower

#print axioms solution
