-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1438_b0
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T21:56:32.983157+00:00
-- url     : https://prove2.me/submissions/a4565804-e51e-4a0e-be0c-5fb826a6abb5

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
theorem support_rectangle_w1438_s0_0 (p : ℝ) (hpa : (4397/1024 : ℝ) ≤ p) (hpb : p ≤ (2199/512 : ℝ)) (x : Fin 3 → ℝ) :
    (-219216199/1250000000 : ℝ)*x 0 + (1489118929/2500000000 : ℝ)*x 1 + (1208322991/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (219216199/1250000000 : ℝ)^2199 ≤ (10339684930283/100000000000000 : ℝ)^1687 := by
    have hnat : (219216199 : ℕ)^2199*100000000000000^1687 ≤ 10339684930283^1687*1250000000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      219216199 1250000000 10339684930283 100000000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1489118929/2500000000 : ℝ)^2199 ≤ (50897828171181/100000000000000 : ℝ)^1687 := by
    have hnat : (1489118929 : ℕ)^2199*100000000000000^1687 ≤ 50897828171181^1687*2500000000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1489118929 2500000000 50897828171181 100000000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1208322991/2500000000 : ℝ)^2199 ≤ (9690621720281/25000000000000 : ℝ)^1687 := by
    have hnat : (1208322991 : ℕ)^2199*25000000000000^1687 ≤ 9690621720281^1687*2500000000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1208322991 2500000000 9690621720281 25000000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2199/512 : ℝ)) 2199 1687 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-219216199/1250000000 : ℝ), (1489118929/2500000000 : ℝ), (1208322991/2500000000 : ℝ)] ![(10339684930283/100000000000000 : ℝ), (50897828171181/100000000000000 : ℝ), (9690621720281/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-219216199/1250000000 : ℝ)|^2199 ≤ (10339684930283/100000000000000 : ℝ)^1687
        have hw : |(-219216199/1250000000 : ℝ)|=(219216199/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1489118929/2500000000 : ℝ)|^2199 ≤ (50897828171181/100000000000000 : ℝ)^1687
        have hw : |(1489118929/2500000000 : ℝ)|=(1489118929/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1208322991/2500000000 : ℝ)|^2199 ≤ (9690621720281/25000000000000 : ℝ)^1687
        have hw : |(1208322991/2500000000 : ℝ)|=(1208322991/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1438_s0_1 (p : ℝ) (hpa : (4397/1024 : ℝ) ≤ p) (hpb : p ≤ (2199/512 : ℝ)) (x : Fin 3 → ℝ) :
    (1098219757/2000000000 : ℝ)*x 0 + (-1193908889/5000000000 : ℝ)*x 1 + (4833292133/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1098219757/2000000000 : ℝ)^2199 ≤ (4577691650603/10000000000000 : ℝ)^1687 := by
    have hnat : (1098219757 : ℕ)^2199*10000000000000^1687 ≤ 4577691650603^1687*2000000000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1098219757 2000000000 4577691650603 10000000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1193908889/5000000000 : ℝ)^2199 ≤ (3092118966613/20000000000000 : ℝ)^1687 := by
    have hnat : (1193908889 : ℕ)^2199*20000000000000^1687 ≤ 3092118966613^1687*5000000000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1193908889 5000000000 3092118966613 20000000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4833292133/10000000000 : ℝ)^2199 ≤ (7752497729567/20000000000000 : ℝ)^1687 := by
    have hnat : (4833292133 : ℕ)^2199*20000000000000^1687 ≤ 7752497729567^1687*10000000000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4833292133 10000000000 7752497729567 20000000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2199/512 : ℝ)) 2199 1687 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1098219757/2000000000 : ℝ), (-1193908889/5000000000 : ℝ), (4833292133/10000000000 : ℝ)] ![(4577691650603/10000000000000 : ℝ), (3092118966613/20000000000000 : ℝ), (7752497729567/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1098219757/2000000000 : ℝ)|^2199 ≤ (4577691650603/10000000000000 : ℝ)^1687
        have hw : |(1098219757/2000000000 : ℝ)|=(1098219757/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1193908889/5000000000 : ℝ)|^2199 ≤ (3092118966613/20000000000000 : ℝ)^1687
        have hw : |(-1193908889/5000000000 : ℝ)|=(1193908889/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4833292133/10000000000 : ℝ)|^2199 ≤ (7752497729567/20000000000000 : ℝ)^1687
        have hw : |(4833292133/10000000000 : ℝ)|=(4833292133/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1438_s0_2 (p : ℝ) (hpa : (4397/1024 : ℝ) ≤ p) (hpb : p ≤ (2199/512 : ℝ)) (x : Fin 3 → ℝ) :
    (5491098909/10000000000 : ℝ)*x 0 + (4833292139/10000000000 : ℝ)*x 1 + (-2387817611/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5491098909/10000000000 : ℝ)^2199 ≤ (91553835707/200000000000 : ℝ)^1687 := by
    have hnat : (5491098909 : ℕ)^2199*200000000000^1687 ≤ 91553835707^1687*10000000000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5491098909 10000000000 91553835707 200000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4833292139/10000000000 : ℝ)^2199 ≤ (38762488710559/100000000000000 : ℝ)^1687 := by
    have hnat : (4833292139 : ℕ)^2199*100000000000000^1687 ≤ 38762488710559^1687*10000000000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4833292139 10000000000 38762488710559 100000000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2387817611/10000000000 : ℝ)^2199 ≤ (15460593423609/100000000000000 : ℝ)^1687 := by
    have hnat : (2387817611 : ℕ)^2199*100000000000000^1687 ≤ 15460593423609^1687*10000000000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2387817611 10000000000 15460593423609 100000000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2199/512 : ℝ)) 2199 1687 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5491098909/10000000000 : ℝ), (4833292139/10000000000 : ℝ), (-2387817611/10000000000 : ℝ)] ![(91553835707/200000000000 : ℝ), (38762488710559/100000000000000 : ℝ), (15460593423609/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5491098909/10000000000 : ℝ)|^2199 ≤ (91553835707/200000000000 : ℝ)^1687
        have hw : |(5491098909/10000000000 : ℝ)|=(5491098909/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4833292139/10000000000 : ℝ)|^2199 ≤ (38762488710559/100000000000000 : ℝ)^1687
        have hw : |(4833292139/10000000000 : ℝ)|=(4833292139/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2387817611/10000000000 : ℝ)|^2199 ≤ (15460593423609/100000000000000 : ℝ)^1687
        have hw : |(-2387817611/10000000000 : ℝ)|=(2387817611/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1438_s0_3 (p : ℝ) (hpa : (4397/1024 : ℝ) ≤ p) (hpb : p ≤ (2199/512 : ℝ)) (x : Fin 3 → ℝ) :
    (33317701/80000000 : ℝ)*x 0 + (155157313/500000000 : ℝ)*x 1 + (86577851/156250000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (33317701/80000000 : ℝ)^2199 ≤ (31924941758449/100000000000000 : ℝ)^1687 := by
    have hnat : (33317701 : ℕ)^2199*100000000000000^1687 ≤ 31924941758449^1687*80000000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      33317701 80000000 31924941758449 100000000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (155157313/500000000 : ℝ)^2199 ≤ (21755325359157/100000000000000 : ℝ)^1687 := by
    have hnat : (155157313 : ℕ)^2199*100000000000000^1687 ≤ 21755325359157^1687*500000000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      155157313 500000000 21755325359157 100000000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (86577851/156250000 : ℝ)^2199 ≤ (5789966608799/12500000000000 : ℝ)^1687 := by
    have hnat : (86577851 : ℕ)^2199*12500000000000^1687 ≤ 5789966608799^1687*156250000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      86577851 156250000 5789966608799 12500000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2199/512 : ℝ)) 2199 1687 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(33317701/80000000 : ℝ), (155157313/500000000 : ℝ), (86577851/156250000 : ℝ)] ![(31924941758449/100000000000000 : ℝ), (21755325359157/100000000000000 : ℝ), (5789966608799/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(33317701/80000000 : ℝ)|^2199 ≤ (31924941758449/100000000000000 : ℝ)^1687
        have hw : |(33317701/80000000 : ℝ)|=(33317701/80000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(155157313/500000000 : ℝ)|^2199 ≤ (21755325359157/100000000000000 : ℝ)^1687
        have hw : |(155157313/500000000 : ℝ)|=(155157313/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(86577851/156250000 : ℝ)|^2199 ≤ (5789966608799/12500000000000 : ℝ)^1687
        have hw : |(86577851/156250000 : ℝ)|=(86577851/156250000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1438_s0_4 (p : ℝ) (hpa : (4397/1024 : ℝ) ≤ p) (hpb : p ≤ (2199/512 : ℝ)) (x : Fin 3 → ℝ) :
    (-109856479/625000000 : ℝ)*x 0 + (2431004841/5000000000 : ℝ)*x 1 + (2963366413/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (109856479/625000000 : ℝ)^2199 ≤ (5185118470259/50000000000000 : ℝ)^1687 := by
    have hnat : (109856479 : ℕ)^2199*50000000000000^1687 ≤ 5185118470259^1687*625000000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      109856479 625000000 5185118470259 50000000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2431004841/5000000000 : ℝ)^2199 ≤ (4882871203139/12500000000000 : ℝ)^1687 := by
    have hnat : (2431004841 : ℕ)^2199*12500000000000^1687 ≤ 4882871203139^1687*5000000000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2431004841 5000000000 4882871203139 12500000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2963366413/5000000000 : ℝ)^2199 ≤ (50566793411147/100000000000000 : ℝ)^1687 := by
    have hnat : (2963366413 : ℕ)^2199*100000000000000^1687 ≤ 50566793411147^1687*5000000000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2963366413 5000000000 50566793411147 100000000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2199/512 : ℝ)) 2199 1687 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-109856479/625000000 : ℝ), (2431004841/5000000000 : ℝ), (2963366413/5000000000 : ℝ)] ![(5185118470259/50000000000000 : ℝ), (4882871203139/12500000000000 : ℝ), (50566793411147/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-109856479/625000000 : ℝ)|^2199 ≤ (5185118470259/50000000000000 : ℝ)^1687
        have hw : |(-109856479/625000000 : ℝ)|=(109856479/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2431004841/5000000000 : ℝ)|^2199 ≤ (4882871203139/12500000000000 : ℝ)^1687
        have hw : |(2431004841/5000000000 : ℝ)|=(2431004841/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2963366413/5000000000 : ℝ)|^2199 ≤ (50566793411147/100000000000000 : ℝ)^1687
        have hw : |(2963366413/5000000000 : ℝ)|=(2963366413/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1438_s0_5 (p : ℝ) (hpa : (4397/1024 : ℝ) ≤ p) (hpb : p ≤ (2199/512 : ℝ)) (x : Fin 3 → ℝ) :
    (1036899507/2000000000 : ℝ)*x 0 + (-1294376619/10000000000 : ℝ)*x 1 + (185210403/312500000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1036899507/2000000000 : ℝ)^2199 ≤ (1327305610227/3125000000000 : ℝ)^1687 := by
    have hnat : (1036899507 : ℕ)^2199*3125000000000^1687 ≤ 1327305610227^1687*2000000000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1036899507 2000000000 1327305610227 3125000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1294376619/10000000000 : ℝ)^2199 ≤ (1739856567369/25000000000000 : ℝ)^1687 := by
    have hnat : (1294376619 : ℕ)^2199*25000000000000^1687 ≤ 1739856567369^1687*10000000000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1294376619 10000000000 1739856567369 25000000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (185210403/312500000 : ℝ)^2199 ≤ (25283397094823/50000000000000 : ℝ)^1687 := by
    have hnat : (185210403 : ℕ)^2199*50000000000000^1687 ≤ 25283397094823^1687*312500000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      185210403 312500000 25283397094823 50000000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2199/512 : ℝ)) 2199 1687 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1036899507/2000000000 : ℝ), (-1294376619/10000000000 : ℝ), (185210403/312500000 : ℝ)] ![(1327305610227/3125000000000 : ℝ), (1739856567369/25000000000000 : ℝ), (25283397094823/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1036899507/2000000000 : ℝ)|^2199 ≤ (1327305610227/3125000000000 : ℝ)^1687
        have hw : |(1036899507/2000000000 : ℝ)|=(1036899507/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1294376619/10000000000 : ℝ)|^2199 ≤ (1739856567369/25000000000000 : ℝ)^1687
        have hw : |(-1294376619/10000000000 : ℝ)|=(1294376619/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(185210403/312500000 : ℝ)|^2199 ≤ (25283397094823/50000000000000 : ℝ)^1687
        have hw : |(185210403/312500000 : ℝ)|=(185210403/312500000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1438_s0_6 (p : ℝ) (hpa : (4397/1024 : ℝ) ≤ p) (hpb : p ≤ (2199/512 : ℝ)) (x : Fin 3 → ℝ) :
    (129612439/250000000 : ℝ)*x 0 + (5926732741/10000000000 : ℝ)*x 1 + (-1294376827/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (129612439/250000000 : ℝ)^2199 ≤ (8494755958847/20000000000000 : ℝ)^1687 := by
    have hnat : (129612439 : ℕ)^2199*20000000000000^1687 ≤ 8494755958847^1687*250000000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      129612439 250000000 8494755958847 20000000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5926732741/10000000000 : ℝ)^2199 ≤ (25283396232913/50000000000000 : ℝ)^1687 := by
    have hnat : (5926732741 : ℕ)^2199*50000000000000^1687 ≤ 25283396232913^1687*10000000000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5926732741 10000000000 25283396232913 50000000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1294376827/10000000000 : ℝ)^2199 ≤ (6959427727237/100000000000000 : ℝ)^1687 := by
    have hnat : (1294376827 : ℕ)^2199*100000000000000^1687 ≤ 6959427727237^1687*10000000000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1294376827 10000000000 6959427727237 100000000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2199/512 : ℝ)) 2199 1687 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(129612439/250000000 : ℝ), (5926732741/10000000000 : ℝ), (-1294376827/10000000000 : ℝ)] ![(8494755958847/20000000000000 : ℝ), (25283396232913/50000000000000 : ℝ), (6959427727237/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(129612439/250000000 : ℝ)|^2199 ≤ (8494755958847/20000000000000 : ℝ)^1687
        have hw : |(129612439/250000000 : ℝ)|=(129612439/250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5926732741/10000000000 : ℝ)|^2199 ≤ (25283396232913/50000000000000 : ℝ)^1687
        have hw : |(5926732741/10000000000 : ℝ)|=(5926732741/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1294376827/10000000000 : ℝ)|^2199 ≤ (6959427727237/100000000000000 : ℝ)^1687
        have hw : |(-1294376827/10000000000 : ℝ)|=(1294376827/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1438_s0_7 (p : ℝ) (hpa : (4397/1024 : ℝ) ≤ p) (hpb : p ≤ (2199/512 : ℝ)) (x : Fin 3 → ℝ) :
    (208666991/500000000 : ℝ)*x 0 + (2739325911/5000000000 : ℝ)*x 1 + (1583851133/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (208666991/500000000 : ℝ)^2199 ≤ (16005586165293/50000000000000 : ℝ)^1687 := by
    have hnat : (208666991 : ℕ)^2199*50000000000000^1687 ≤ 16005586165293^1687*500000000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      208666991 500000000 16005586165293 50000000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2739325911/5000000000 : ℝ)^2199 ≤ (45641705721529/100000000000000 : ℝ)^1687 := by
    have hnat : (2739325911 : ℕ)^2199*100000000000000^1687 ≤ 45641705721529^1687*5000000000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2739325911 5000000000 45641705721529 100000000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1583851133/5000000000 : ℝ)^2199 ≤ (5586780485659/25000000000000 : ℝ)^1687 := by
    have hnat : (1583851133 : ℕ)^2199*25000000000000^1687 ≤ 5586780485659^1687*5000000000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1583851133 5000000000 5586780485659 25000000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2199/512 : ℝ)) 2199 1687 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(208666991/500000000 : ℝ), (2739325911/5000000000 : ℝ), (1583851133/5000000000 : ℝ)] ![(16005586165293/50000000000000 : ℝ), (45641705721529/100000000000000 : ℝ), (5586780485659/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(208666991/500000000 : ℝ)|^2199 ≤ (16005586165293/50000000000000 : ℝ)^1687
        have hw : |(208666991/500000000 : ℝ)|=(208666991/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2739325911/5000000000 : ℝ)|^2199 ≤ (45641705721529/100000000000000 : ℝ)^1687
        have hw : |(2739325911/5000000000 : ℝ)|=(2739325911/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1583851133/5000000000 : ℝ)|^2199 ≤ (5586780485659/25000000000000 : ℝ)^1687
        have hw : |(1583851133/5000000000 : ℝ)|=(1583851133/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1438_s0 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4397/1024 : ℝ) ≤ p) (hpb : p ≤ (2199/512 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (158523503/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2/5 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (0 : ℝ)*pair X i i ≤ pair X i h) :
    (2111/100000 : ℝ)*pair X 0 0 ≤ pair X 0 1 ∧ pair X 0 1 ≤ (6549/25000 : ℝ)*pair X 0 0 := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (2/5 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (0 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (2/5 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (0 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (2/5 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (0 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (2/5 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (0 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (2/5 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (0 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (2/5 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (0 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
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
  have base19 : ((1 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    linarith only [(f.coord 1 2).2]
  have base23 : ((1 : ℝ)*X 2 1+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    linarith only [(f.coord 2 1).2]
  have base32 : ((1 : ℝ)*X 0 1+(1 : ℝ)*X 1 1+(1 : ℝ)*X 2 1+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    linarith only [(f.column 1).2]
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
  have hpowlo : (0 : ℝ) ^ (4397/1024 : ℝ) ≤ (0 : ℝ) := by
    have hpowers : (0 : ℝ)^4397 ≤ (0 : ℝ)^1024 := by
      have hnat : (0 : ℕ)^4397*1^1024 ≤ 0^1024*1^4397 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        0 1 0 1 4397 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (0 : ℝ)) (X := (0 : ℝ)) (by norm_num) (by norm_num) 4397 1024 (by norm_num) hpowers
    exact h
  have hpowhi : (2/5 : ℝ) ^ (4397/1024 : ℝ) ≤ (244442872246873851/12500000000000000000 : ℝ) := by
    have hpowers : (2/5 : ℝ)^4397 ≤ (244442872246873851/12500000000000000000 : ℝ)^1024 := by
      have hnat : (2 : ℕ)^4397*12500000000000000000^1024 ≤ 244442872246873851^1024*5^4397 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2 5 244442872246873851 12500000000000000000 4397 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (2/5 : ℝ)) (X := (244442872246873851/12500000000000000000 : ℝ)) (by norm_num) (by norm_num) 4397 1024 (by norm_num) hpowers
    exact h
  have hcorner00 : (1 : ℝ) ≤ (1 : ℝ) ^ (4397/1024 : ℝ) := by
    have hpowers : (1 : ℝ)^1024 ≤ (1 : ℝ)^4397 := by
      have hnat : (1 : ℕ)^1024*1^4397 ≤ 1^4397*1^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        1 1 1 1 1024 4397 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (1 : ℝ)) (X := (1 : ℝ)) (by norm_num) 4397 1024 (by norm_num) hpowers
    exact h
  have hcorner10 : (12744442872246873851/12500000000000000000 : ℝ) ≤ (5022602079828049/5000000000000000 : ℝ) ^ (4397/1024 : ℝ) := by
    have hpowers : (12744442872246873851/12500000000000000000 : ℝ)^1024 ≤ (5022602079828049/5000000000000000 : ℝ)^4397 := by
      have hnat : (12744442872246873851 : ℕ)^1024*5000000000000000^4397 ≤ 5022602079828049^4397*12500000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        12744442872246873851 12500000000000000000 5022602079828049 5000000000000000 1024 4397 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5022602079828049/5000000000000000 : ℝ)) (X := (12744442872246873851/12500000000000000000 : ℝ)) (by norm_num) 4397 1024 (by norm_num) hpowers
    exact h
  have hcorner11 : (6494442872246873851/6250000000000000000 : ℝ) ≤ (2522602079828049/2500000000000000 : ℝ) ^ (4397/1024 : ℝ) := by
    have hpowers : (6494442872246873851/6250000000000000000 : ℝ)^1024 ≤ (2522602079828049/2500000000000000 : ℝ)^4397 := by
      have hnat : (6494442872246873851 : ℕ)^1024*2500000000000000^4397 ≤ 2522602079828049^4397*6250000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        6494442872246873851 6250000000000000000 2522602079828049 2500000000000000 1024 4397 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2522602079828049/2500000000000000 : ℝ)) (X := (6494442872246873851/6250000000000000000 : ℝ)) (by norm_num) 4397 1024 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(0 : ℝ) ≤ ((1 : ℝ)+2*(22602079828049/2000000000000000 : ℝ)*(0 : ℝ))^(4397/1024 : ℝ) := by
    rw [show (1 : ℝ)+2*(22602079828049/2000000000000000 : ℝ)*(0 : ℝ)=(1 : ℝ) by norm_num, show 1+2*(0 : ℝ)=(1 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(244442872246873851/12500000000000000000 : ℝ)+(0 : ℝ) ≤ ((1 : ℝ)+(22602079828049/2000000000000000 : ℝ)*((2/5 : ℝ)+(0 : ℝ)))^(4397/1024 : ℝ) := by
    rw [show (1 : ℝ)+(22602079828049/2000000000000000 : ℝ)*((2/5 : ℝ)+(0 : ℝ))=(5022602079828049/5000000000000000 : ℝ) by norm_num, show 1+(244442872246873851/12500000000000000000 : ℝ)+(0 : ℝ)=(12744442872246873851/12500000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(244442872246873851/12500000000000000000 : ℝ) ≤ ((1 : ℝ)+2*(22602079828049/2000000000000000 : ℝ)*(2/5 : ℝ))^(4397/1024 : ℝ) := by
    rw [show (1 : ℝ)+2*(22602079828049/2000000000000000 : ℝ)*(2/5 : ℝ)=(2522602079828049/2500000000000000 : ℝ) by norm_num, show 1+2*(244442872246873851/12500000000000000000 : ℝ)=(6494442872246873851/6250000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (1 : ℝ)*(X 1 0+X 2 0)+(22602079828049/2000000000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4397/1024 : ℝ)) (lo := (0 : ℝ)) (hi := (2/5 : ℝ)) (c := (1 : ℝ)) (alpha := (22602079828049/2000000000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (1 : ℝ)*(X 0 1+X 2 1)+(22602079828049/2000000000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4397/1024 : ℝ)) (lo := (0 : ℝ)) (hi := (2/5 : ℝ)) (c := (1 : ℝ)) (alpha := (22602079828049/2000000000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (1 : ℝ)*(X 0 2+X 1 2)+(22602079828049/2000000000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4397/1024 : ℝ)) (lo := (0 : ℝ)) (hi := (2/5 : ℝ)) (c := (1 : ℝ)) (alpha := (22602079828049/2000000000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-219216199/1250000000 : ℝ)*X 0 0+(1489118929/2500000000 : ℝ)*X 0 1+(1208322991/2500000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1438_s0_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((1098219757/2000000000 : ℝ)*X 1 0+(-1193908889/5000000000 : ℝ)*X 1 1+(4833292133/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1438_s0_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((5491098909/10000000000 : ℝ)*X 2 0+(4833292139/10000000000 : ℝ)*X 2 1+(-2387817611/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1438_s0_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((33317701/80000000 : ℝ)*X 0 0+(155157313/500000000 : ℝ)*X 0 1+(86577851/156250000 : ℝ)*X 0 2+(33317701/80000000 : ℝ)*X 1 0+(155157313/500000000 : ℝ)*X 1 1+(86577851/156250000 : ℝ)*X 1 2+(33317701/80000000 : ℝ)*X 2 0+(155157313/500000000 : ℝ)*X 2 1+(86577851/156250000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1438_s0_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-109856479/625000000 : ℝ)*X 0 0+(2431004841/5000000000 : ℝ)*X 0 1+(2963366413/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1438_s0_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((1036899507/2000000000 : ℝ)*X 1 0+(-1294376619/10000000000 : ℝ)*X 1 1+(185210403/312500000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1438_s0_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((129612439/250000000 : ℝ)*X 2 0+(5926732741/10000000000 : ℝ)*X 2 1+(-1294376827/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1438_s0_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((208666991/500000000 : ℝ)*X 0 0+(2739325911/5000000000 : ℝ)*X 0 1+(1583851133/5000000000 : ℝ)*X 0 2+(208666991/500000000 : ℝ)*X 1 0+(2739325911/5000000000 : ℝ)*X 1 1+(1583851133/5000000000 : ℝ)*X 1 2+(208666991/500000000 : ℝ)*X 2 0+(2739325911/5000000000 : ℝ)*X 2 1+(1583851133/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1438_s0_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  simp only [pair0,Pi.add_apply]
  constructor
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (487753054284049700072277/100000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (588240457/50000000000000 : ℝ)*(base19) + (117105921/10000000000000 : ℝ)*(base23) + (145641899/100000000000000 : ℝ)*(upper3) + (3504311/25000000000000 : ℝ)*(upper4) + (86915803/50000000000000 : ℝ)*(upper5) + (650269138803209/100000000000000 : ℝ)*(major0) + (650269138803209/100000000000000 : ℝ)*(major1) + (650269138803209/100000000000000 : ℝ)*(major2) + (89033013599723/10000000000000 : ℝ)*(sp0) + (13911458191443/1562500000000 : ℝ)*(sp1) + (111291666209257/12500000000000 : ℝ)*(sp2) + (410201703112363/100000000000000 : ℝ)*(sp3) + (1091184009/25000000000000 : ℝ)*(sp4) + (955588217/50000000000000 : ℝ)*(sp7) + (410203614288797/100000000000000 : ℝ)*(f.failure) + (445167250366633/50000000000000 : ℝ)*(f.sum) + (256746500309241/100000000000000000000000000000 : ℝ)*base65 + (756319897409241/200000000000000000000000000000 : ℝ)*base67 + (911367496990759/200000000000000000000000000000 : ℝ)*base70 + (1577772954409241/200000000000000000000000000000 : ℝ)*base71 + (81702242209241/100000000000000000000000000000 : ℝ)*base73 + (1062721368990759/200000000000000000000000000000 : ℝ)*base76 + (552450437609241/200000000000000000000000000000 : ℝ)*base77 + (434175812990759/200000000000000000000000000000 : ℝ)*base80 + (45171796590759/100000000000000000000000000000 : ℝ)*base82 + (54095891/10000000000000000000000 : ℝ)*base89 + (54095891/10000000000000000000000 : ℝ)*base91 + (54095891/10000000000000000000000 : ℝ)*base93 + hcertificate_margin
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (30822487764839994495789/6250000000000000000000000000 : ℝ) := by norm_num
    linear_combination (1125709213/100000000000000 : ℝ)*(base19) + (1134940633/100000000000000 : ℝ)*(base23) + (63442413/50000000000000 : ℝ)*(base32) + (86131739/50000000000000 : ℝ)*(upper3) + (94717951/100000000000000 : ℝ)*(upper5) + (42872914512529/6250000000000 : ℝ)*(major0) + (42872914512529/6250000000000 : ℝ)*(major1) + (42872914512529/6250000000000 : ℝ)*(major2) + (2678173683/100000000000000 : ℝ)*(sp1) + (1378844939/50000000000000 : ℝ)*(sp2) + (469605373519513/50000000000000 : ℝ)*(sp4) + (939206943156131/100000000000000 : ℝ)*(sp5) + (234801713602129/25000000000000 : ℝ)*(sp6) + (43272222609047/10000000000000 : ℝ)*(sp7) + (6761286765239/1562500000000 : ℝ)*(f.failure) + (469605373519513/50000000000000 : ℝ)*(f.sum) + (452549724079/6250000000000000000000000000 : ℝ)*base66 + (7140349774079/12500000000000000000000000000 : ℝ)*base68 + (52971069925921/12500000000000000000000000000 : ℝ)*base69 + (4105869374079/12500000000000000000000000000 : ℝ)*base72 + (2377391855329/6250000000000000000000000000 : ℝ)*base74 + (57229601811579/12500000000000000000000000000 : ℝ)*base76 + (52374017149079/12500000000000000000000000000 : ℝ)*base78 + (55388370599079/12500000000000000000000000000 : ℝ)*base80 + (26728820938421/6250000000000000000000000000 : ℝ)*base81 + (1/100000000000000 : ℝ)*base85 + (1/100000000000000 : ℝ)*base87 + (87783/156250000000000000000 : ℝ)*base90 + (87783/156250000000000000000 : ℝ)*base92 + (87783/156250000000000000000 : ℝ)*base94 + hcertificate_margin
theorem rectangle_w1438_s0 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4397/1024 : ℝ) ≤ p) (hpb : p ≤ (2199/512 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (158523503/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2/5 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (0 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (2111/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (6549/25000 : ℝ)*pair X i i := by
  exact frame_interval_of_base (base_rectangle_w1438_s0 p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 40000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle HlawkaSchatten.DiagonalCutoff6
theorem support_rectangle_w1438_s1_0 (p : ℝ) (hpa : (4397/1024 : ℝ) ≤ p) (hpb : p ≤ (2199/512 : ℝ)) (x : Fin 3 → ℝ) :
    (-481202941/2500000000 : ℝ)*x 0 + (5601639167/10000000000 : ℝ)*x 1 + (253921801/500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (481202941/2500000000 : ℝ)^2199 ≤ (1459190603697/12500000000000 : ℝ)^1687 := by
    have hnat : (481202941 : ℕ)^2199*12500000000000^1687 ≤ 1459190603697^1687*2500000000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      481202941 2500000000 1459190603697 12500000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5601639167/10000000000 : ℝ)^2199 ≤ (11745444364221/25000000000000 : ℝ)^1687 := by
    have hnat : (5601639167 : ℕ)^2199*25000000000000^1687 ≤ 11745444364221^1687*10000000000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5601639167 10000000000 11745444364221 25000000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (253921801/500000000 : ℝ)^2199 ≤ (10336174427443/25000000000000 : ℝ)^1687 := by
    have hnat : (253921801 : ℕ)^2199*25000000000000^1687 ≤ 10336174427443^1687*500000000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      253921801 500000000 10336174427443 25000000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2199/512 : ℝ)) 2199 1687 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-481202941/2500000000 : ℝ), (5601639167/10000000000 : ℝ), (253921801/500000000 : ℝ)] ![(1459190603697/12500000000000 : ℝ), (11745444364221/25000000000000 : ℝ), (10336174427443/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-481202941/2500000000 : ℝ)|^2199 ≤ (1459190603697/12500000000000 : ℝ)^1687
        have hw : |(-481202941/2500000000 : ℝ)|=(481202941/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5601639167/10000000000 : ℝ)|^2199 ≤ (11745444364221/25000000000000 : ℝ)^1687
        have hw : |(5601639167/10000000000 : ℝ)|=(5601639167/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(253921801/500000000 : ℝ)|^2199 ≤ (10336174427443/25000000000000 : ℝ)^1687
        have hw : |(253921801/500000000 : ℝ)|=(253921801/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1438_s1_1 (p : ℝ) (hpa : (4397/1024 : ℝ) ≤ p) (hpb : p ≤ (2199/512 : ℝ)) (x : Fin 3 → ℝ) :
    (5395908521/10000000000 : ℝ)*x 0 + (-34404081/156250000 : ℝ)*x 1 + (5078437461/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5395908521/10000000000 : ℝ)^2199 ≤ (22372622609917/50000000000000 : ℝ)^1687 := by
    have hnat : (5395908521 : ℕ)^2199*50000000000000^1687 ≤ 22372622609917^1687*10000000000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5395908521 10000000000 22372622609917 50000000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (34404081/156250000 : ℝ)^2199 ≤ (13910041764947/100000000000000 : ℝ)^1687 := by
    have hnat : (34404081 : ℕ)^2199*100000000000000^1687 ≤ 13910041764947^1687*156250000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      34404081 156250000 13910041764947 100000000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5078437461/10000000000 : ℝ)^2199 ≤ (41344713001761/100000000000000 : ℝ)^1687 := by
    have hnat : (5078437461 : ℕ)^2199*100000000000000^1687 ≤ 41344713001761^1687*10000000000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5078437461 10000000000 41344713001761 100000000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2199/512 : ℝ)) 2199 1687 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5395908521/10000000000 : ℝ), (-34404081/156250000 : ℝ), (5078437461/10000000000 : ℝ)] ![(22372622609917/50000000000000 : ℝ), (13910041764947/100000000000000 : ℝ), (41344713001761/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5395908521/10000000000 : ℝ)|^2199 ≤ (22372622609917/50000000000000 : ℝ)^1687
        have hw : |(5395908521/10000000000 : ℝ)|=(5395908521/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-34404081/156250000 : ℝ)|^2199 ≤ (13910041764947/100000000000000 : ℝ)^1687
        have hw : |(-34404081/156250000 : ℝ)|=(34404081/156250000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5078437461/10000000000 : ℝ)|^2199 ≤ (41344713001761/100000000000000 : ℝ)^1687
        have hw : |(5078437461/10000000000 : ℝ)|=(5078437461/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1438_s1_2 (p : ℝ) (hpa : (4397/1024 : ℝ) ≤ p) (hpb : p ≤ (2199/512 : ℝ)) (x : Fin 3 → ℝ) :
    (2697954841/5000000000 : ℝ)*x 0 + (5078436143/10000000000 : ℝ)*x 1 + (-1100930679/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2697954841/5000000000 : ℝ)^2199 ≤ (11186314442321/25000000000000 : ℝ)^1687 := by
    have hnat : (2697954841 : ℕ)^2199*25000000000000^1687 ≤ 11186314442321^1687*5000000000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2697954841 5000000000 11186314442321 25000000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5078436143/10000000000 : ℝ)^2199 ≤ (2584043688441/6250000000000 : ℝ)^1687 := by
    have hnat : (5078436143 : ℕ)^2199*6250000000000^1687 ≤ 2584043688441^1687*10000000000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5078436143 10000000000 2584043688441 6250000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1100930679/5000000000 : ℝ)^2199 ≤ (3477510799447/25000000000000 : ℝ)^1687 := by
    have hnat : (1100930679 : ℕ)^2199*25000000000000^1687 ≤ 3477510799447^1687*5000000000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1100930679 5000000000 3477510799447 25000000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2199/512 : ℝ)) 2199 1687 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2697954841/5000000000 : ℝ), (5078436143/10000000000 : ℝ), (-1100930679/5000000000 : ℝ)] ![(11186314442321/25000000000000 : ℝ), (2584043688441/6250000000000 : ℝ), (3477510799447/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2697954841/5000000000 : ℝ)|^2199 ≤ (11186314442321/25000000000000 : ℝ)^1687
        have hw : |(2697954841/5000000000 : ℝ)|=(2697954841/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5078436143/10000000000 : ℝ)|^2199 ≤ (2584043688441/6250000000000 : ℝ)^1687
        have hw : |(5078436143/10000000000 : ℝ)|=(5078436143/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1100930679/5000000000 : ℝ)|^2199 ≤ (3477510799447/25000000000000 : ℝ)^1687
        have hw : |(-1100930679/5000000000 : ℝ)|=(1100930679/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1438_s1_3 (p : ℝ) (hpa : (4397/1024 : ℝ) ≤ p) (hpb : p ≤ (2199/512 : ℝ)) (x : Fin 3 → ℝ) :
    (4275001671/10000000000 : ℝ)*x 0 + (3740737689/10000000000 : ℝ)*x 1 + (4876331221/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4275001671/10000000000 : ℝ)^2199 ≤ (33031358606217/100000000000000 : ℝ)^1687 := by
    have hnat : (4275001671 : ℕ)^2199*100000000000000^1687 ≤ 33031358606217^1687*10000000000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4275001671 10000000000 33031358606217 100000000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3740737689/10000000000 : ℝ)^2199 ≤ (1734726203911/6250000000000 : ℝ)^1687 := by
    have hnat : (3740737689 : ℕ)^2199*6250000000000^1687 ≤ 1734726203911^1687*10000000000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3740737689 10000000000 1734726203911 6250000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4876331221/10000000000 : ℝ)^2199 ≤ (39213022120833/100000000000000 : ℝ)^1687 := by
    have hnat : (4876331221 : ℕ)^2199*100000000000000^1687 ≤ 39213022120833^1687*10000000000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4876331221 10000000000 39213022120833 100000000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2199/512 : ℝ)) 2199 1687 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4275001671/10000000000 : ℝ), (3740737689/10000000000 : ℝ), (4876331221/10000000000 : ℝ)] ![(33031358606217/100000000000000 : ℝ), (1734726203911/6250000000000 : ℝ), (39213022120833/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4275001671/10000000000 : ℝ)|^2199 ≤ (33031358606217/100000000000000 : ℝ)^1687
        have hw : |(4275001671/10000000000 : ℝ)|=(4275001671/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3740737689/10000000000 : ℝ)|^2199 ≤ (1734726203911/6250000000000 : ℝ)^1687
        have hw : |(3740737689/10000000000 : ℝ)|=(3740737689/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4876331221/10000000000 : ℝ)|^2199 ≤ (39213022120833/100000000000000 : ℝ)^1687
        have hw : |(4876331221/10000000000 : ℝ)|=(4876331221/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1438_s1_4 (p : ℝ) (hpa : (4397/1024 : ℝ) ≤ p) (hpb : p ≤ (2199/512 : ℝ)) (x : Fin 3 → ℝ) :
    (-962598863/5000000000 : ℝ)*x 0 + (1016905617/2000000000 : ℝ)*x 1 + (2797722257/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (962598863/5000000000 : ℝ)^2199 ≤ (5838288053361/50000000000000 : ℝ)^1687 := by
    have hnat : (962598863 : ℕ)^2199*50000000000000^1687 ≤ 5838288053361^1687*5000000000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      962598863 5000000000 5838288053361 50000000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1016905617/2000000000 : ℝ)^2199 ≤ (41409358876877/100000000000000 : ℝ)^1687 := by
    have hnat : (1016905617 : ℕ)^2199*100000000000000^1687 ≤ 41409358876877^1687*2000000000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1016905617 2000000000 41409358876877 100000000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2797722257/5000000000 : ℝ)^2199 ≤ (23457032502597/50000000000000 : ℝ)^1687 := by
    have hnat : (2797722257 : ℕ)^2199*50000000000000^1687 ≤ 23457032502597^1687*5000000000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2797722257 5000000000 23457032502597 50000000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2199/512 : ℝ)) 2199 1687 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-962598863/5000000000 : ℝ), (1016905617/2000000000 : ℝ), (2797722257/5000000000 : ℝ)] ![(5838288053361/50000000000000 : ℝ), (41409358876877/100000000000000 : ℝ), (23457032502597/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-962598863/5000000000 : ℝ)|^2199 ≤ (5838288053361/50000000000000 : ℝ)^1687
        have hw : |(-962598863/5000000000 : ℝ)|=(962598863/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1016905617/2000000000 : ℝ)|^2199 ≤ (41409358876877/100000000000000 : ℝ)^1687
        have hw : |(1016905617/2000000000 : ℝ)|=(1016905617/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2797722257/5000000000 : ℝ)|^2199 ≤ (23457032502597/50000000000000 : ℝ)^1687
        have hw : |(2797722257/5000000000 : ℝ)|=(2797722257/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1438_s1_5 (p : ℝ) (hpa : (4397/1024 : ℝ) ≤ p) (hpb : p ≤ (2199/512 : ℝ)) (x : Fin 3 → ℝ) :
    (10518239/20000000 : ℝ)*x 0 + (-842426827/5000000000 : ℝ)*x 1 + (1119088907/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (10518239/20000000 : ℝ)^2199 ≤ (43272390835213/100000000000000 : ℝ)^1687 := by
    have hnat : (10518239 : ℕ)^2199*100000000000000^1687 ≤ 43272390835213^1687*20000000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      10518239 20000000 43272390835213 100000000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (842426827/5000000000 : ℝ)^2199 ≤ (9813543912017/100000000000000 : ℝ)^1687 := by
    have hnat : (842426827 : ℕ)^2199*100000000000000^1687 ≤ 9813543912017^1687*5000000000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      842426827 5000000000 9813543912017 100000000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1119088907/2000000000 : ℝ)^2199 ≤ (23457032617351/50000000000000 : ℝ)^1687 := by
    have hnat : (1119088907 : ℕ)^2199*50000000000000^1687 ≤ 23457032617351^1687*2000000000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1119088907 2000000000 23457032617351 50000000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2199/512 : ℝ)) 2199 1687 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(10518239/20000000 : ℝ), (-842426827/5000000000 : ℝ), (1119088907/2000000000 : ℝ)] ![(43272390835213/100000000000000 : ℝ), (9813543912017/100000000000000 : ℝ), (23457032617351/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(10518239/20000000 : ℝ)|^2199 ≤ (43272390835213/100000000000000 : ℝ)^1687
        have hw : |(10518239/20000000 : ℝ)|=(10518239/20000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-842426827/5000000000 : ℝ)|^2199 ≤ (9813543912017/100000000000000 : ℝ)^1687
        have hw : |(-842426827/5000000000 : ℝ)|=(842426827/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1119088907/2000000000 : ℝ)|^2199 ≤ (23457032617351/50000000000000 : ℝ)^1687
        have hw : |(1119088907/2000000000 : ℝ)|=(1119088907/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1438_s1_6 (p : ℝ) (hpa : (4397/1024 : ℝ) ≤ p) (hpb : p ≤ (2199/512 : ℝ)) (x : Fin 3 → ℝ) :
    (5259119431/10000000000 : ℝ)*x 0 + (349715281/625000000 : ℝ)*x 1 + (-105303363/625000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5259119431/10000000000 : ℝ)^2199 ≤ (4327239009517/10000000000000 : ℝ)^1687 := by
    have hnat : (5259119431 : ℕ)^2199*10000000000000^1687 ≤ 4327239009517^1687*10000000000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5259119431 10000000000 4327239009517 10000000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (349715281/625000000 : ℝ)^2199 ≤ (46914064808473/100000000000000 : ℝ)^1687 := by
    have hnat : (349715281 : ℕ)^2199*100000000000000^1687 ≤ 46914064808473^1687*625000000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      349715281 625000000 46914064808473 100000000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (105303363/625000000 : ℝ)^2199 ≤ (9813545081233/100000000000000 : ℝ)^1687 := by
    have hnat : (105303363 : ℕ)^2199*100000000000000^1687 ≤ 9813545081233^1687*625000000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      105303363 625000000 9813545081233 100000000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2199/512 : ℝ)) 2199 1687 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5259119431/10000000000 : ℝ), (349715281/625000000 : ℝ), (-105303363/625000000 : ℝ)] ![(4327239009517/10000000000000 : ℝ), (46914064808473/100000000000000 : ℝ), (9813545081233/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5259119431/10000000000 : ℝ)|^2199 ≤ (4327239009517/10000000000000 : ℝ)^1687
        have hw : |(5259119431/10000000000 : ℝ)|=(5259119431/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(349715281/625000000 : ℝ)|^2199 ≤ (46914064808473/100000000000000 : ℝ)^1687
        have hw : |(349715281/625000000 : ℝ)|=(349715281/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-105303363/625000000 : ℝ)|^2199 ≤ (9813545081233/100000000000000 : ℝ)^1687
        have hw : |(-105303363/625000000 : ℝ)|=(105303363/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1438_s1_7 (p : ℝ) (hpa : (4397/1024 : ℝ) ≤ p) (hpb : p ≤ (2199/512 : ℝ)) (x : Fin 3 → ℝ) :
    (4275839833/10000000000 : ℝ)*x 0 + (4863109877/10000000000 : ℝ)*x 1 + (3754180723/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4275839833/10000000000 : ℝ)^2199 ≤ (33039800525249/100000000000000 : ℝ)^1687 := by
    have hnat : (4275839833 : ℕ)^2199*100000000000000^1687 ≤ 33039800525249^1687*10000000000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4275839833 10000000000 33039800525249 100000000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4863109877/10000000000 : ℝ)^2199 ≤ (19537246028667/50000000000000 : ℝ)^1687 := by
    have hnat : (4863109877 : ℕ)^2199*50000000000000^1687 ≤ 19537246028667^1687*10000000000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4863109877 10000000000 19537246028667 50000000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3754180723/10000000000 : ℝ)^2199 ≤ (2788570739683/10000000000000 : ℝ)^1687 := by
    have hnat : (3754180723 : ℕ)^2199*10000000000000^1687 ≤ 2788570739683^1687*10000000000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3754180723 10000000000 2788570739683 10000000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2199/512 : ℝ)) 2199 1687 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4275839833/10000000000 : ℝ), (4863109877/10000000000 : ℝ), (3754180723/10000000000 : ℝ)] ![(33039800525249/100000000000000 : ℝ), (19537246028667/50000000000000 : ℝ), (2788570739683/10000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4275839833/10000000000 : ℝ)|^2199 ≤ (33039800525249/100000000000000 : ℝ)^1687
        have hw : |(4275839833/10000000000 : ℝ)|=(4275839833/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4863109877/10000000000 : ℝ)|^2199 ≤ (19537246028667/50000000000000 : ℝ)^1687
        have hw : |(4863109877/10000000000 : ℝ)|=(4863109877/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(3754180723/10000000000 : ℝ)|^2199 ≤ (2788570739683/10000000000000 : ℝ)^1687
        have hw : |(3754180723/10000000000 : ℝ)|=(3754180723/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1438_s1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4397/1024 : ℝ) ≤ p) (hpb : p ≤ (2199/512 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (158523503/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (6549/25000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (2111/100000 : ℝ)*pair X i i ≤ pair X i h) :
    (309/4000 : ℝ)*pair X 0 0 ≤ pair X 0 1 ∧ pair X 0 1 ≤ (18787/100000 : ℝ)*pair X 0 0 := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (6549/25000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (2111/100000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (6549/25000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (2111/100000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (6549/25000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (2111/100000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (6549/25000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (2111/100000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (6549/25000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (2111/100000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (6549/25000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (2111/100000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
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
  have base1 : ((1 : ℝ)*N 0+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 0]
  have base19 : ((1 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    linarith only [(f.coord 1 2).2]
  have base23 : ((1 : ℝ)*X 2 1+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    linarith only [(f.coord 2 1).2]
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
  have hpowlo : (2111/100000 : ℝ) ^ (4397/1024 : ℝ) ≤ (6389164991961/100000000000000000000 : ℝ) := by
    have hpowers : (2111/100000 : ℝ)^4397 ≤ (6389164991961/100000000000000000000 : ℝ)^1024 := by
      have hnat : (2111 : ℕ)^4397*100000000000000000000^1024 ≤ 6389164991961^1024*100000^4397 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2111 100000 6389164991961 100000000000000000000 4397 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (2111/100000 : ℝ)) (X := (6389164991961/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 4397 1024 (by norm_num) hpowers
    exact h
  have hpowhi : (6549/25000 : ℝ) ^ (4397/1024 : ℝ) ≤ (317638273616309603/100000000000000000000 : ℝ) := by
    have hpowers : (6549/25000 : ℝ)^4397 ≤ (317638273616309603/100000000000000000000 : ℝ)^1024 := by
      have hnat : (6549 : ℕ)^4397*100000000000000000000^1024 ≤ 317638273616309603^1024*25000^4397 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        6549 25000 317638273616309603 100000000000000000000 4397 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (6549/25000 : ℝ)) (X := (317638273616309603/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 4397 1024 (by norm_num) hpowers
    exact h
  have hcorner00 : (50000006389164991961/50000000000000000000 : ℝ) ≤ (10000000297589477/10000000000000000 : ℝ) ^ (4397/1024 : ℝ) := by
    have hpowers : (50000006389164991961/50000000000000000000 : ℝ)^1024 ≤ (10000000297589477/10000000000000000 : ℝ)^4397 := by
      have hnat : (50000006389164991961 : ℕ)^1024*10000000000000000^4397 ≤ 10000000297589477^4397*50000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50000006389164991961 50000000000000000000 10000000297589477 10000000000000000 1024 4397 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10000000297589477/10000000000000000 : ℝ)) (X := (50000006389164991961/50000000000000000000 : ℝ)) (by norm_num) 4397 1024 (by norm_num) hpowers
    exact h
  have hcorner10 : (25079411165695325391/25000000000000000000 : ℝ) ≤ (2001477701090191/2000000000000000 : ℝ) ^ (4397/1024 : ℝ) := by
    have hpowers : (25079411165695325391/25000000000000000000 : ℝ)^1024 ≤ (2001477701090191/2000000000000000 : ℝ)^4397 := by
      have hnat : (25079411165695325391 : ℕ)^1024*2000000000000000^4397 ≤ 2001477701090191^4397*25000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        25079411165695325391 25000000000000000000 2001477701090191 2000000000000000 1024 4397 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2001477701090191/2000000000000000 : ℝ)) (X := (25079411165695325391/25000000000000000000 : ℝ)) (by norm_num) 4397 1024 (by norm_num) hpowers
    exact h
  have hcorner11 : (50317638273616309603/50000000000000000000 : ℝ) ≤ (10014776713312433/10000000000000000 : ℝ) ^ (4397/1024 : ℝ) := by
    have hpowers : (50317638273616309603/50000000000000000000 : ℝ)^1024 ≤ (10014776713312433/10000000000000000 : ℝ)^4397 := by
      have hnat : (50317638273616309603 : ℕ)^1024*10000000000000000^4397 ≤ 10014776713312433^4397*50000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50317638273616309603 50000000000000000000 10014776713312433 10000000000000000 1024 4397 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10014776713312433/10000000000000000 : ℝ)) (X := (50317638273616309603/50000000000000000000 : ℝ)) (by norm_num) 4397 1024 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(6389164991961/100000000000000000000 : ℝ) ≤ ((240818814153851393429/240850000000000000000 : ℝ)+2*(3694103930739/1204250000000000 : ℝ)*(2111/100000 : ℝ))^(4397/1024 : ℝ) := by
    rw [show (240818814153851393429/240850000000000000000 : ℝ)+2*(3694103930739/1204250000000000 : ℝ)*(2111/100000 : ℝ)=(10000000297589477/10000000000000000 : ℝ) by norm_num, show 1+2*(6389164991961/100000000000000000000 : ℝ)=(50000006389164991961/50000000000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(317638273616309603/100000000000000000000 : ℝ)+(6389164991961/100000000000000000000 : ℝ) ≤ ((240818814153851393429/240850000000000000000 : ℝ)+(3694103930739/1204250000000000 : ℝ)*((6549/25000 : ℝ)+(2111/100000 : ℝ)))^(4397/1024 : ℝ) := by
    rw [show (240818814153851393429/240850000000000000000 : ℝ)+(3694103930739/1204250000000000 : ℝ)*((6549/25000 : ℝ)+(2111/100000 : ℝ))=(2001477701090191/2000000000000000 : ℝ) by norm_num, show 1+(317638273616309603/100000000000000000000 : ℝ)+(6389164991961/100000000000000000000 : ℝ)=(25079411165695325391/25000000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(317638273616309603/100000000000000000000 : ℝ) ≤ ((240818814153851393429/240850000000000000000 : ℝ)+2*(3694103930739/1204250000000000 : ℝ)*(6549/25000 : ℝ))^(4397/1024 : ℝ) := by
    rw [show (240818814153851393429/240850000000000000000 : ℝ)+2*(3694103930739/1204250000000000 : ℝ)*(6549/25000 : ℝ)=(10014776713312433/10000000000000000 : ℝ) by norm_num, show 1+2*(317638273616309603/100000000000000000000 : ℝ)=(50317638273616309603/50000000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (240818814153851393429/240850000000000000000 : ℝ)*(X 1 0+X 2 0)+(3694103930739/1204250000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4397/1024 : ℝ)) (lo := (2111/100000 : ℝ)) (hi := (6549/25000 : ℝ)) (c := (240818814153851393429/240850000000000000000 : ℝ)) (alpha := (3694103930739/1204250000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (240818814153851393429/240850000000000000000 : ℝ)*(X 0 1+X 2 1)+(3694103930739/1204250000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4397/1024 : ℝ)) (lo := (2111/100000 : ℝ)) (hi := (6549/25000 : ℝ)) (c := (240818814153851393429/240850000000000000000 : ℝ)) (alpha := (3694103930739/1204250000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (240818814153851393429/240850000000000000000 : ℝ)*(X 0 2+X 1 2)+(3694103930739/1204250000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4397/1024 : ℝ)) (lo := (2111/100000 : ℝ)) (hi := (6549/25000 : ℝ)) (c := (240818814153851393429/240850000000000000000 : ℝ)) (alpha := (3694103930739/1204250000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-481202941/2500000000 : ℝ)*X 0 0+(5601639167/10000000000 : ℝ)*X 0 1+(253921801/500000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1438_s1_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((5395908521/10000000000 : ℝ)*X 1 0+(-34404081/156250000 : ℝ)*X 1 1+(5078437461/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1438_s1_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((2697954841/5000000000 : ℝ)*X 2 0+(5078436143/10000000000 : ℝ)*X 2 1+(-1100930679/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1438_s1_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((4275001671/10000000000 : ℝ)*X 0 0+(3740737689/10000000000 : ℝ)*X 0 1+(4876331221/10000000000 : ℝ)*X 0 2+(4275001671/10000000000 : ℝ)*X 1 0+(3740737689/10000000000 : ℝ)*X 1 1+(4876331221/10000000000 : ℝ)*X 1 2+(4275001671/10000000000 : ℝ)*X 2 0+(3740737689/10000000000 : ℝ)*X 2 1+(4876331221/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1438_s1_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-962598863/5000000000 : ℝ)*X 0 0+(1016905617/2000000000 : ℝ)*X 0 1+(2797722257/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1438_s1_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((10518239/20000000 : ℝ)*X 1 0+(-842426827/5000000000 : ℝ)*X 1 1+(1119088907/2000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1438_s1_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((5259119431/10000000000 : ℝ)*X 2 0+(349715281/625000000 : ℝ)*X 2 1+(-105303363/625000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1438_s1_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((4275839833/10000000000 : ℝ)*X 0 0+(4863109877/10000000000 : ℝ)*X 0 1+(3754180723/10000000000 : ℝ)*X 0 2+(4275839833/10000000000 : ℝ)*X 1 0+(4863109877/10000000000 : ℝ)*X 1 1+(3754180723/10000000000 : ℝ)*X 1 2+(4275839833/10000000000 : ℝ)*X 2 0+(4863109877/10000000000 : ℝ)*X 2 1+(3754180723/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1438_s1_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  simp only [pair0,Pi.add_apply]
  constructor
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (12565409108599907363454769827/1505312500000000000000000000000000 : ℝ) := by norm_num
    linear_combination (2740813/50000000000000 : ℝ)*(base1) + (1428882751/100000000000000 : ℝ)*(base19) + (1840130863/100000000000000 : ℝ)*(base23) + (67540623/50000000000000 : ℝ)*(upper3) + (72810409/50000000000000 : ℝ)*(upper5) + (174496464279193/12500000000000 : ℝ)*(major0) + (174496464279193/12500000000000 : ℝ)*(major1) + (174496464279193/12500000000000 : ℝ)*(major2) + (1911318221288181/100000000000000 : ℝ)*(sp0) + (1911333049554611/100000000000000 : ℝ)*(sp1) + (3822665276613/200000000000 : ℝ)*(sp2) + (55037652551709/6250000000000 : ℝ)*(sp3) + (16262630807/100000000000000 : ℝ)*(sp4) + (3112737443/50000000000000 : ℝ)*(sp7) + (440304335891929/50000000000000 : ℝ)*(f.failure) + (1911334478437363/100000000000000 : ℝ)*(f.sum) + (1171988011649/3763281250000000000000000000 : ℝ)*base66 + (15850417158229522797/3010625000000000000000000000000000 : ℝ)*base67 + (8178034554654522797/3010625000000000000000000000000000 : ℝ)*base69 + (25882875385066397797/3010625000000000000000000000000000 : ℝ)*base71 + (140981853573959/60212500000000000000000000000 : ℝ)*base74 + (24912713280466397797/3010625000000000000000000000000000 : ℝ)*base75 + (5760482080958272797/3010625000000000000000000000000000 : ℝ)*base77 + (4258518371400772797/3010625000000000000000000000000000 : ℝ)*base79 + (112911086413909/60212500000000000000000000000 : ℝ)*base82 + (1/100000000000000 : ℝ)*base84 + (1/100000000000000 : ℝ)*base86 + (14507287/5000000000000000000000 : ℝ)*base89 + (14507287/5000000000000000000000 : ℝ)*base91 + (14507287/5000000000000000000000 : ℝ)*base93 + (1/50000000000000 : ℝ)*base96 + hcertificate_margin
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (47408828962593208203778854111/6021250000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (63252971/100000000000000 : ℝ)*(base1) + (166977939/10000000000000 : ℝ)*(base19) + (326827761/20000000000000 : ℝ)*(base23) + (48089811/25000000000000 : ℝ)*(upper3) + (41358999/25000000000000 : ℝ)*(upper5) + (714759506145247/50000000000000 : ℝ)*(major0) + (714759506145247/50000000000000 : ℝ)*(major1) + (714759506145247/50000000000000 : ℝ)*(major2) + (2474926293/25000000000000 : ℝ)*(sp1) + (9516644547/100000000000000 : ℝ)*(sp2) + (391453360780027/20000000000000 : ℝ)*(sp4) + (1957255171162603/100000000000000 : ℝ)*(sp5) + (489313897465953/25000000000000 : ℝ)*(sp6) + (180354191645597/20000000000000 : ℝ)*(sp7) + (225442755370239/25000000000000 : ℝ)*(f.failure) + (489316685161791/25000000000000 : ℝ)*(f.sum) + (186601995445243/120425000000000000000000000000 : ℝ)*base66 + (4350601487821981963/12042500000000000000000000000000000 : ℝ)*base67 + (101142878950759481963/12042500000000000000000000000000000 : ℝ)*base69 + (42678792531199481963/12042500000000000000000000000000000 : ℝ)*base71 + (232668091214743/120425000000000000000000000000 : ℝ)*base74 + (27752376082288018037/12042500000000000000000000000000000 : ℝ)*base76 + (144607442938145518037/12042500000000000000000000000000000 : ℝ)*base78 + (78160896408156981963/12042500000000000000000000000000000 : ℝ)*base79 + (500953855781107/120425000000000000000000000000 : ℝ)*base81 + (1/100000000000000 : ℝ)*base85 + (1772783/2500000000000000000000 : ℝ)*base90 + (1772783/2500000000000000000000 : ℝ)*base92 + (1772783/2500000000000000000000 : ℝ)*base94 + hcertificate_margin
theorem rectangle_w1438_s1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4397/1024 : ℝ) ≤ p) (hpb : p ≤ (2199/512 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (158523503/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (6549/25000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (2111/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (309/4000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (18787/100000 : ℝ)*pair X i i := by
  exact frame_interval_of_base (base_rectangle_w1438_s1 p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 40000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle HlawkaSchatten.DiagonalCutoff6
theorem support_rectangle_w1438_s2_0 (p : ℝ) (hpa : (4397/1024 : ℝ) ≤ p) (hpb : p ≤ (2199/512 : ℝ)) (x : Fin 3 → ℝ) :
    (-978638481/5000000000 : ℝ)*x 0 + (5456181227/10000000000 : ℝ)*x 1 + (5202986359/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (978638481/5000000000 : ℝ)^2199 ≤ (5965414787013/50000000000000 : ℝ)^1687 := by
    have hnat : (978638481 : ℕ)^2199*50000000000000^1687 ≤ 5965414787013^1687*5000000000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      978638481 5000000000 5965414787013 50000000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5456181227/10000000000 : ℝ)^2199 ≤ (1134946119591/2500000000000 : ℝ)^1687 := by
    have hnat : (5456181227 : ℕ)^2199*2500000000000^1687 ≤ 1134946119591^1687*10000000000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5456181227 10000000000 1134946119591 2500000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5202986359/10000000000 : ℝ)^2199 ≤ (53339157021/125000000000 : ℝ)^1687 := by
    have hnat : (5202986359 : ℕ)^2199*125000000000^1687 ≤ 53339157021^1687*10000000000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5202986359 10000000000 53339157021 125000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2199/512 : ℝ)) 2199 1687 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-978638481/5000000000 : ℝ), (5456181227/10000000000 : ℝ), (5202986359/10000000000 : ℝ)] ![(5965414787013/50000000000000 : ℝ), (1134946119591/2500000000000 : ℝ), (53339157021/125000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-978638481/5000000000 : ℝ)|^2199 ≤ (5965414787013/50000000000000 : ℝ)^1687
        have hw : |(-978638481/5000000000 : ℝ)|=(978638481/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5456181227/10000000000 : ℝ)|^2199 ≤ (1134946119591/2500000000000 : ℝ)^1687
        have hw : |(5456181227/10000000000 : ℝ)|=(5456181227/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5202986359/10000000000 : ℝ)|^2199 ≤ (53339157021/125000000000 : ℝ)^1687
        have hw : |(5202986359/10000000000 : ℝ)|=(5202986359/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1438_s2_1 (p : ℝ) (hpa : (4397/1024 : ℝ) ≤ p) (hpb : p ≤ (2199/512 : ℝ)) (x : Fin 3 → ℝ) :
    (5359574271/10000000000 : ℝ)*x 0 + (-1043746813/5000000000 : ℝ)*x 1 + (2601493101/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5359574271/10000000000 : ℝ)^2199 ≤ (887058079517/2000000000000 : ℝ)^1687 := by
    have hnat : (5359574271 : ℕ)^2199*2000000000000^1687 ≤ 887058079517^1687*10000000000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5359574271 10000000000 887058079517 2000000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1043746813/5000000000 : ℝ)^2199 ≤ (3243943019151/25000000000000 : ℝ)^1687 := by
    have hnat : (1043746813 : ℕ)^2199*25000000000000^1687 ≤ 3243943019151^1687*5000000000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1043746813 5000000000 3243943019151 25000000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2601493101/5000000000 : ℝ)^2199 ≤ (42671323938409/100000000000000 : ℝ)^1687 := by
    have hnat : (2601493101 : ℕ)^2199*100000000000000^1687 ≤ 42671323938409^1687*5000000000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2601493101 5000000000 42671323938409 100000000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2199/512 : ℝ)) 2199 1687 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5359574271/10000000000 : ℝ), (-1043746813/5000000000 : ℝ), (2601493101/5000000000 : ℝ)] ![(887058079517/2000000000000 : ℝ), (3243943019151/25000000000000 : ℝ), (42671323938409/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5359574271/10000000000 : ℝ)|^2199 ≤ (887058079517/2000000000000 : ℝ)^1687
        have hw : |(5359574271/10000000000 : ℝ)|=(5359574271/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1043746813/5000000000 : ℝ)|^2199 ≤ (3243943019151/25000000000000 : ℝ)^1687
        have hw : |(-1043746813/5000000000 : ℝ)|=(1043746813/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2601493101/5000000000 : ℝ)|^2199 ≤ (42671323938409/100000000000000 : ℝ)^1687
        have hw : |(2601493101/5000000000 : ℝ)|=(2601493101/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1438_s2_2 (p : ℝ) (hpa : (4397/1024 : ℝ) ≤ p) (hpb : p ≤ (2199/512 : ℝ)) (x : Fin 3 → ℝ) :
    (5359573819/10000000000 : ℝ)*x 0 + (81296667/156250000 : ℝ)*x 1 + (-2087493587/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5359573819/10000000000 : ℝ)^2199 ≤ (2772056193757/6250000000000 : ℝ)^1687 := by
    have hnat : (5359573819 : ℕ)^2199*6250000000000^1687 ≤ 2772056193757^1687*10000000000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5359573819 10000000000 2772056193757 6250000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (81296667/156250000 : ℝ)^2199 ≤ (42671329133939/100000000000000 : ℝ)^1687 := by
    have hnat : (81296667 : ℕ)^2199*100000000000000^1687 ≤ 42671329133939^1687*156250000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      81296667 156250000 42671329133939 100000000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2087493587/10000000000 : ℝ)^2199 ≤ (12975771760607/100000000000000 : ℝ)^1687 := by
    have hnat : (2087493587 : ℕ)^2199*100000000000000^1687 ≤ 12975771760607^1687*10000000000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2087493587 10000000000 12975771760607 100000000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2199/512 : ℝ)) 2199 1687 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5359573819/10000000000 : ℝ), (81296667/156250000 : ℝ), (-2087493587/10000000000 : ℝ)] ![(2772056193757/6250000000000 : ℝ), (42671329133939/100000000000000 : ℝ), (12975771760607/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5359573819/10000000000 : ℝ)|^2199 ≤ (2772056193757/6250000000000 : ℝ)^1687
        have hw : |(5359573819/10000000000 : ℝ)|=(5359573819/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(81296667/156250000 : ℝ)|^2199 ≤ (42671329133939/100000000000000 : ℝ)^1687
        have hw : |(81296667/156250000 : ℝ)|=(81296667/156250000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2087493587/10000000000 : ℝ)|^2199 ≤ (12975771760607/100000000000000 : ℝ)^1687
        have hw : |(-2087493587/10000000000 : ℝ)|=(2087493587/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1438_s2_3 (p : ℝ) (hpa : (4397/1024 : ℝ) ≤ p) (hpb : p ≤ (2199/512 : ℝ)) (x : Fin 3 → ℝ) :
    (4297940989/10000000000 : ℝ)*x 0 + (503877381/1250000000 : ℝ)*x 1 + (2290285779/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4297940989/10000000000 : ℝ)^2199 ≤ (33262583105267/100000000000000 : ℝ)^1687 := by
    have hnat : (4297940989 : ℕ)^2199*100000000000000^1687 ≤ 33262583105267^1687*10000000000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4297940989 10000000000 33262583105267 100000000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (503877381/1250000000 : ℝ)^2199 ≤ (7648905909903/25000000000000 : ℝ)^1687 := by
    have hnat : (503877381 : ℕ)^2199*25000000000000^1687 ≤ 7648905909903^1687*1250000000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      503877381 1250000000 7648905909903 25000000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2290285779/5000000000 : ℝ)^2199 ≤ (36141793241243/100000000000000 : ℝ)^1687 := by
    have hnat : (2290285779 : ℕ)^2199*100000000000000^1687 ≤ 36141793241243^1687*5000000000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2290285779 5000000000 36141793241243 100000000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2199/512 : ℝ)) 2199 1687 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4297940989/10000000000 : ℝ), (503877381/1250000000 : ℝ), (2290285779/5000000000 : ℝ)] ![(33262583105267/100000000000000 : ℝ), (7648905909903/25000000000000 : ℝ), (36141793241243/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4297940989/10000000000 : ℝ)|^2199 ≤ (33262583105267/100000000000000 : ℝ)^1687
        have hw : |(4297940989/10000000000 : ℝ)|=(4297940989/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(503877381/1250000000 : ℝ)|^2199 ≤ (7648905909903/25000000000000 : ℝ)^1687
        have hw : |(503877381/1250000000 : ℝ)|=(503877381/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2290285779/5000000000 : ℝ)|^2199 ≤ (36141793241243/100000000000000 : ℝ)^1687
        have hw : |(2290285779/5000000000 : ℝ)|=(2290285779/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1438_s2_4 (p : ℝ) (hpa : (4397/1024 : ℝ) ≤ p) (hpb : p ≤ (2199/512 : ℝ)) (x : Fin 3 → ℝ) :
    (-1957320733/10000000000 : ℝ)*x 0 + (1040884433/2000000000 : ℝ)*x 1 + (2727366897/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1957320733/10000000000 : ℝ)^2199 ≤ (1193117736351/10000000000000 : ℝ)^1687 := by
    have hnat : (1957320733 : ℕ)^2199*10000000000000^1687 ≤ 1193117736351^1687*10000000000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1957320733 10000000000 1193117736351 10000000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1040884433/2000000000 : ℝ)^2199 ≤ (4268667558723/10000000000000 : ℝ)^1687 := by
    have hnat : (1040884433 : ℕ)^2199*10000000000000^1687 ≤ 4268667558723^1687*2000000000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1040884433 2000000000 4268667558723 10000000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2727366897/5000000000 : ℝ)^2199 ≤ (9076429405481/20000000000000 : ℝ)^1687 := by
    have hnat : (2727366897 : ℕ)^2199*20000000000000^1687 ≤ 9076429405481^1687*5000000000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2727366897 5000000000 9076429405481 20000000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2199/512 : ℝ)) 2199 1687 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1957320733/10000000000 : ℝ), (1040884433/2000000000 : ℝ), (2727366897/5000000000 : ℝ)] ![(1193117736351/10000000000000 : ℝ), (4268667558723/10000000000000 : ℝ), (9076429405481/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1957320733/10000000000 : ℝ)|^2199 ≤ (1193117736351/10000000000000 : ℝ)^1687
        have hw : |(-1957320733/10000000000 : ℝ)|=(1957320733/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1040884433/2000000000 : ℝ)|^2199 ≤ (4268667558723/10000000000000 : ℝ)^1687
        have hw : |(1040884433/2000000000 : ℝ)|=(1040884433/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2727366897/5000000000 : ℝ)|^2199 ≤ (9076429405481/20000000000000 : ℝ)^1687
        have hw : |(2727366897/5000000000 : ℝ)|=(2727366897/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1438_s2_5 (p : ℝ) (hpa : (4397/1024 : ℝ) ≤ p) (hpb : p ≤ (2199/512 : ℝ)) (x : Fin 3 → ℝ) :
    (529367967/1000000000 : ℝ)*x 0 + (-1835745417/10000000000 : ℝ)*x 1 + (2727367273/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (529367967/1000000000 : ℝ)^2199 ≤ (43643426860139/100000000000000 : ℝ)^1687 := by
    have hnat : (529367967 : ℕ)^2199*100000000000000^1687 ≤ 43643426860139^1687*1000000000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      529367967 1000000000 43643426860139 100000000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1835745417/10000000000 : ℝ)^2199 ≤ (10974417948027/100000000000000 : ℝ)^1687 := by
    have hnat : (1835745417 : ℕ)^2199*100000000000000^1687 ≤ 10974417948027^1687*10000000000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1835745417 10000000000 10974417948027 100000000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2727367273/5000000000 : ℝ)^2199 ≤ (5672769397837/12500000000000 : ℝ)^1687 := by
    have hnat : (2727367273 : ℕ)^2199*12500000000000^1687 ≤ 5672769397837^1687*5000000000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2727367273 5000000000 5672769397837 12500000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2199/512 : ℝ)) 2199 1687 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(529367967/1000000000 : ℝ), (-1835745417/10000000000 : ℝ), (2727367273/5000000000 : ℝ)] ![(43643426860139/100000000000000 : ℝ), (10974417948027/100000000000000 : ℝ), (5672769397837/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(529367967/1000000000 : ℝ)|^2199 ≤ (43643426860139/100000000000000 : ℝ)^1687
        have hw : |(529367967/1000000000 : ℝ)|=(529367967/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1835745417/10000000000 : ℝ)|^2199 ≤ (10974417948027/100000000000000 : ℝ)^1687
        have hw : |(-1835745417/10000000000 : ℝ)|=(1835745417/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2727367273/5000000000 : ℝ)|^2199 ≤ (5672769397837/12500000000000 : ℝ)^1687
        have hw : |(2727367273/5000000000 : ℝ)|=(2727367273/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1438_s2_6 (p : ℝ) (hpa : (4397/1024 : ℝ) ≤ p) (hpb : p ≤ (2199/512 : ℝ)) (x : Fin 3 → ℝ) :
    (2646839659/5000000000 : ℝ)*x 0 + (2727367241/5000000000 : ℝ)*x 1 + (-1835745991/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2646839659/5000000000 : ℝ)^2199 ≤ (43643423077333/100000000000000 : ℝ)^1687 := by
    have hnat : (2646839659 : ℕ)^2199*100000000000000^1687 ≤ 43643423077333^1687*5000000000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2646839659 5000000000 43643423077333 100000000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2727367241/5000000000 : ℝ)^2199 ≤ (45382154488629/100000000000000 : ℝ)^1687 := by
    have hnat : (2727367241 : ℕ)^2199*100000000000000^1687 ≤ 45382154488629^1687*5000000000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2727367241 5000000000 45382154488629 100000000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1835745991/10000000000 : ℝ)^2199 ≤ (10974422420947/100000000000000 : ℝ)^1687 := by
    have hnat : (1835745991 : ℕ)^2199*100000000000000^1687 ≤ 10974422420947^1687*10000000000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1835745991 10000000000 10974422420947 100000000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2199/512 : ℝ)) 2199 1687 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2646839659/5000000000 : ℝ), (2727367241/5000000000 : ℝ), (-1835745991/10000000000 : ℝ)] ![(43643423077333/100000000000000 : ℝ), (45382154488629/100000000000000 : ℝ), (10974422420947/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2646839659/5000000000 : ℝ)|^2199 ≤ (43643423077333/100000000000000 : ℝ)^1687
        have hw : |(2646839659/5000000000 : ℝ)|=(2646839659/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2727367241/5000000000 : ℝ)|^2199 ≤ (45382154488629/100000000000000 : ℝ)^1687
        have hw : |(2727367241/5000000000 : ℝ)|=(2727367241/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1835745991/10000000000 : ℝ)|^2199 ≤ (10974422420947/100000000000000 : ℝ)^1687
        have hw : |(-1835745991/10000000000 : ℝ)|=(1835745991/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1438_s2_7 (p : ℝ) (hpa : (4397/1024 : ℝ) ≤ p) (hpb : p ≤ (2199/512 : ℝ)) (x : Fin 3 → ℝ) :
    (4298036111/10000000000 : ℝ)*x 0 + (4577455979/10000000000 : ℝ)*x 1 + (504270019/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4298036111/10000000000 : ℝ)^2199 ≤ (16631771350273/50000000000000 : ℝ)^1687 := by
    have hnat : (4298036111 : ℕ)^2199*50000000000000^1687 ≤ 16631771350273^1687*10000000000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4298036111 10000000000 16631771350273 50000000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4577455979/10000000000 : ℝ)^2199 ≤ (1128429785107/3125000000000 : ℝ)^1687 := by
    have hnat : (4577455979 : ℕ)^2199*3125000000000^1687 ≤ 1128429785107^1687*10000000000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4577455979 10000000000 1128429785107 3125000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (504270019/1250000000 : ℝ)^2199 ≤ (24501363327/80000000000 : ℝ)^1687 := by
    have hnat : (504270019 : ℕ)^2199*80000000000^1687 ≤ 24501363327^1687*1250000000^2199 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      504270019 1250000000 24501363327 80000000000 2199 1687 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2199/512 : ℝ)) 2199 1687 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4298036111/10000000000 : ℝ), (4577455979/10000000000 : ℝ), (504270019/1250000000 : ℝ)] ![(16631771350273/50000000000000 : ℝ), (1128429785107/3125000000000 : ℝ), (24501363327/80000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4298036111/10000000000 : ℝ)|^2199 ≤ (16631771350273/50000000000000 : ℝ)^1687
        have hw : |(4298036111/10000000000 : ℝ)|=(4298036111/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4577455979/10000000000 : ℝ)|^2199 ≤ (1128429785107/3125000000000 : ℝ)^1687
        have hw : |(4577455979/10000000000 : ℝ)|=(4577455979/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(504270019/1250000000 : ℝ)|^2199 ≤ (24501363327/80000000000 : ℝ)^1687
        have hw : |(504270019/1250000000 : ℝ)|=(504270019/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1438_s2 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4397/1024 : ℝ) ≤ p) (hpb : p ≤ (2199/512 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (158523503/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (18787/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (309/4000 : ℝ)*pair X i i ≤ pair X i h) :
    (2083/20000 : ℝ)*pair X 0 0 ≤ pair X 0 1 ∧ pair X 0 1 ≤ (3943/25000 : ℝ)*pair X 0 0 := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (18787/100000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (309/4000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (18787/100000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (309/4000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (18787/100000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (309/4000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (18787/100000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (309/4000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (18787/100000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (309/4000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (18787/100000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (309/4000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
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
  have base19 : ((1 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    linarith only [(f.coord 1 2).2]
  have base21 : ((1 : ℝ)*X 2 0+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    linarith only [(f.coord 2 0).2]
  have base23 : ((1 : ℝ)*X 2 1+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    linarith only [(f.coord 2 1).2]
  have base29 : ((-1 : ℝ)*N 1+(-1 : ℝ)*N 2+(1 : ℝ)*P 0) ≤ (0 : ℝ) := by
    linarith only [f.Ptriangle 0, f.sum]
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
  have hpowlo : (309/4000 : ℝ) ^ (4397/1024 : ℝ) ≤ (838816433514601/50000000000000000000 : ℝ) := by
    have hpowers : (309/4000 : ℝ)^4397 ≤ (838816433514601/50000000000000000000 : ℝ)^1024 := by
      have hnat : (309 : ℕ)^4397*50000000000000000000^1024 ≤ 838816433514601^1024*4000^4397 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        309 4000 838816433514601 50000000000000000000 4397 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (309/4000 : ℝ)) (X := (838816433514601/50000000000000000000 : ℝ)) (by norm_num) (by norm_num) 4397 1024 (by norm_num) hpowers
    exact h
  have hpowhi : (18787/100000 : ℝ) ^ (4397/1024 : ℝ) ≤ (15241002491201377/20000000000000000000 : ℝ) := by
    have hpowers : (18787/100000 : ℝ)^4397 ≤ (15241002491201377/20000000000000000000 : ℝ)^1024 := by
      have hnat : (18787 : ℕ)^4397*20000000000000000000^1024 ≤ 15241002491201377^1024*100000^4397 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        18787 100000 15241002491201377 20000000000000000000 4397 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (18787/100000 : ℝ)) (X := (15241002491201377/20000000000000000000 : ℝ)) (by norm_num) (by norm_num) 4397 1024 (by norm_num) hpowers
    exact h
  have hcorner00 : (25000838816433514601/25000000000000000000 : ℝ) ≤ (5000039069227839/5000000000000000 : ℝ) ^ (4397/1024 : ℝ) := by
    have hpowers : (25000838816433514601/25000000000000000000 : ℝ)^1024 ≤ (5000039069227839/5000000000000000 : ℝ)^4397 := by
      have hnat : (25000838816433514601 : ℕ)^1024*5000000000000000^4397 ≤ 5000039069227839^4397*25000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        25000838816433514601 25000000000000000000 5000039069227839 5000000000000000 1024 4397 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5000039069227839/5000000000000000 : ℝ)) (X := (25000838816433514601/25000000000000000000 : ℝ)) (by norm_num) 4397 1024 (by norm_num) hpowers
    exact h
  have hcorner10 : (100077882645323036087/100000000000000000000 : ℝ) ≤ (2500453309164907/2500000000000000 : ℝ) ^ (4397/1024 : ℝ) := by
    have hpowers : (100077882645323036087/100000000000000000000 : ℝ)^1024 ≤ (2500453309164907/2500000000000000 : ℝ)^4397 := by
      have hnat : (100077882645323036087 : ℕ)^1024*2500000000000000^4397 ≤ 2500453309164907^4397*100000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        100077882645323036087 100000000000000000000 2500453309164907 2500000000000000 1024 4397 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2500453309164907/2500000000000000 : ℝ)) (X := (100077882645323036087/100000000000000000000 : ℝ)) (by norm_num) 4397 1024 (by norm_num) hpowers
    exact h
  have hcorner11 : (10015241002491201377/10000000000000000000 : ℝ) ≤ (5001774167431789/5000000000000000 : ℝ) ^ (4397/1024 : ℝ) := by
    have hpowers : (10015241002491201377/10000000000000000000 : ℝ)^1024 ≤ (5001774167431789/5000000000000000 : ℝ)^4397 := by
      have hnat : (10015241002491201377 : ℕ)^1024*5000000000000000^4397 ≤ 5001774167431789^4397*10000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        10015241002491201377 10000000000000000000 5001774167431789 5000000000000000 1024 4397 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5001774167431789/5000000000000000 : ℝ)) (X := (10015241002491201377/10000000000000000000 : ℝ)) (by norm_num) 4397 1024 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(838816433514601/50000000000000000000 : ℝ) ≤ ((13824257137543210317/13827500000000000000 : ℝ)+2*(34701964079/22124000000000 : ℝ)*(309/4000 : ℝ))^(4397/1024 : ℝ) := by
    rw [show (13824257137543210317/13827500000000000000 : ℝ)+2*(34701964079/22124000000000 : ℝ)*(309/4000 : ℝ)=(5000039069227839/5000000000000000 : ℝ) by norm_num, show 1+2*(838816433514601/50000000000000000000 : ℝ)=(25000838816433514601/25000000000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(15241002491201377/20000000000000000000 : ℝ)+(838816433514601/50000000000000000000 : ℝ) ≤ ((13824257137543210317/13827500000000000000 : ℝ)+(34701964079/22124000000000 : ℝ)*((18787/100000 : ℝ)+(309/4000 : ℝ)))^(4397/1024 : ℝ) := by
    rw [show (13824257137543210317/13827500000000000000 : ℝ)+(34701964079/22124000000000 : ℝ)*((18787/100000 : ℝ)+(309/4000 : ℝ))=(2500453309164907/2500000000000000 : ℝ) by norm_num, show 1+(15241002491201377/20000000000000000000 : ℝ)+(838816433514601/50000000000000000000 : ℝ)=(100077882645323036087/100000000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(15241002491201377/20000000000000000000 : ℝ) ≤ ((13824257137543210317/13827500000000000000 : ℝ)+2*(34701964079/22124000000000 : ℝ)*(18787/100000 : ℝ))^(4397/1024 : ℝ) := by
    rw [show (13824257137543210317/13827500000000000000 : ℝ)+2*(34701964079/22124000000000 : ℝ)*(18787/100000 : ℝ)=(5001774167431789/5000000000000000 : ℝ) by norm_num, show 1+2*(15241002491201377/20000000000000000000 : ℝ)=(10015241002491201377/10000000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (13824257137543210317/13827500000000000000 : ℝ)*(X 1 0+X 2 0)+(34701964079/22124000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4397/1024 : ℝ)) (lo := (309/4000 : ℝ)) (hi := (18787/100000 : ℝ)) (c := (13824257137543210317/13827500000000000000 : ℝ)) (alpha := (34701964079/22124000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (13824257137543210317/13827500000000000000 : ℝ)*(X 0 1+X 2 1)+(34701964079/22124000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4397/1024 : ℝ)) (lo := (309/4000 : ℝ)) (hi := (18787/100000 : ℝ)) (c := (13824257137543210317/13827500000000000000 : ℝ)) (alpha := (34701964079/22124000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (13824257137543210317/13827500000000000000 : ℝ)*(X 0 2+X 1 2)+(34701964079/22124000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4397/1024 : ℝ)) (lo := (309/4000 : ℝ)) (hi := (18787/100000 : ℝ)) (c := (13824257137543210317/13827500000000000000 : ℝ)) (alpha := (34701964079/22124000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-978638481/5000000000 : ℝ)*X 0 0+(5456181227/10000000000 : ℝ)*X 0 1+(5202986359/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1438_s2_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((5359574271/10000000000 : ℝ)*X 1 0+(-1043746813/5000000000 : ℝ)*X 1 1+(2601493101/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1438_s2_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((5359573819/10000000000 : ℝ)*X 2 0+(81296667/156250000 : ℝ)*X 2 1+(-2087493587/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1438_s2_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((4297940989/10000000000 : ℝ)*X 0 0+(503877381/1250000000 : ℝ)*X 0 1+(2290285779/5000000000 : ℝ)*X 0 2+(4297940989/10000000000 : ℝ)*X 1 0+(503877381/1250000000 : ℝ)*X 1 1+(2290285779/5000000000 : ℝ)*X 1 2+(4297940989/10000000000 : ℝ)*X 2 0+(503877381/1250000000 : ℝ)*X 2 1+(2290285779/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1438_s2_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-1957320733/10000000000 : ℝ)*X 0 0+(1040884433/2000000000 : ℝ)*X 0 1+(2727366897/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1438_s2_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((529367967/1000000000 : ℝ)*X 1 0+(-1835745417/10000000000 : ℝ)*X 1 1+(2727367273/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1438_s2_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((2646839659/5000000000 : ℝ)*X 2 0+(2727367241/5000000000 : ℝ)*X 2 1+(-1835745991/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1438_s2_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((4298036111/10000000000 : ℝ)*X 0 0+(4577455979/10000000000 : ℝ)*X 0 1+(504270019/1250000000 : ℝ)*X 0 2+(4298036111/10000000000 : ℝ)*X 1 0+(4577455979/10000000000 : ℝ)*X 1 1+(504270019/1250000000 : ℝ)*X 1 2+(4298036111/10000000000 : ℝ)*X 2 0+(4577455979/10000000000 : ℝ)*X 2 1+(504270019/1250000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1438_s2_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  simp only [pair0,Pi.add_apply]
  constructor
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (631765346982269091227382843/86421875000000000000000000000000 : ℝ) := by norm_num
    linear_combination (48843831/5000000000000 : ℝ)*(base19) + (402871277/100000000000000 : ℝ)*(base23) + (32280757/25000000000000 : ℝ)*(lower2) + (126533579/50000000000000 : ℝ)*(upper3) + (34076873/100000000000000 : ℝ)*(upper5) + (180288044877217/6250000000000 : ℝ)*(major0) + (180288044877217/6250000000000 : ℝ)*(major1) + (180288044877217/6250000000000 : ℝ)*(major2) + (987384628243857/25000000000000 : ℝ)*(sp0) + (197477181741621/5000000000000 : ℝ)*(sp1) + (987386052209441/25000000000000 : ℝ)*(sp2) + (363933275380181/20000000000000 : ℝ)*(sp3) + (6098733613/100000000000000 : ℝ)*(sp4) + (775473257/12500000000000 : ℝ)*(sp7) + (1819672580686961/100000000000000 : ℝ)*(f.failure) + (3949544611709041/100000000000000 : ℝ)*(f.sum) + (1741354160591/1382750000000000000000000000 : ℝ)*base65 + (450113277756605793/43210937500000000000000000000000 : ℝ)*base68 + (689816539656039711/86421875000000000000000000000000 : ℝ)*base70 + (224014529563737957/43210937500000000000000000000000 : ℝ)*base71 + (2225118440403/691375000000000000000000000 : ℝ)*base74 + (279254678633461/86421875000000000000000000000000 : ℝ)*base76 + (239389714262637043/43210937500000000000000000000000 : ℝ)*base78 + (723067184946977211/86421875000000000000000000000000 : ℝ)*base80 + (8328481773807/2765500000000000000000000000 : ℝ)*base82 + (1/100000000000000 : ℝ)*base86 + (4144383/10000000000000000000000 : ℝ)*base89 + (4144383/10000000000000000000000 : ℝ)*base91 + (4144383/10000000000000000000000 : ℝ)*base93 + hcertificate_margin
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (450132913324187603979579711/138275000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (106782753/100000000000000 : ℝ)*(base21) + (11664047/10000000000000 : ℝ)*(base29) + (5550113/12500000000000 : ℝ)*(upper3) + (125332053/100000000000000 : ℝ)*(lower4) + (729454871243931/25000000000000 : ℝ)*(major0) + (583563920323239/20000000000000 : ℝ)*(major1) + (583563920323239/20000000000000 : ℝ)*(major2) + (7649821967/100000000000000 : ℝ)*(sp1) + (1171974107/50000000000000 : ℝ)*(sp2) + (1352611071/50000000000000 : ℝ)*(sp3) + (499377047718659/12500000000000 : ℝ)*(sp4) + (3995008615286833/100000000000000 : ℝ)*(sp5) + (1997506907188917/50000000000000 : ℝ)*(sp6) + (460155001937361/25000000000000 : ℝ)*(sp7) + (1840622712971587/100000000000000 : ℝ)*(f.failure) + (499377047718659/12500000000000 : ℝ)*(f.sum) + (22248110469299/5531000000000000000000000000 : ℝ)*base65 + (797658986948681763/276550000000000000000000000000000 : ℝ)*base67 + (2821852391047318237/276550000000000000000000000000000 : ℝ)*base70 + (6250716869783679877/345687500000000000000000000000000 : ℝ)*base71 + (31915428902087/11062000000000000000000000000 : ℝ)*base73 + (1193925490216356763/276550000000000000000000000000000 : ℝ)*base75 + (868734584600132623/345687500000000000000000000000000 : ℝ)*base78 + (3231018001620556763/276550000000000000000000000000000 : ℝ)*base79 + (12949454868061/11062000000000000000000000000 : ℝ)*base81 + (1/50000000000000 : ℝ)*base86 + (1/100000000000000 : ℝ)*base88 + (110709261/10000000000000000000000 : ℝ)*base89 + (10709261/10000000000000000000000 : ℝ)*base91 + (10709261/10000000000000000000000 : ℝ)*base93 + (1/100000000000000 : ℝ)*base96 + hcertificate_margin
theorem rectangle_w1438_s2 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4397/1024 : ℝ) ≤ p) (hpb : p ≤ (2199/512 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (158523503/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (18787/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (309/4000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (2083/20000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (3943/25000 : ℝ)*pair X i i := by
  exact frame_interval_of_base (base_rectangle_w1438_s2 p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
theorem rectangle_block_w1438_b0 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4397/1024 : ℝ) ≤ p) (hpb : p ≤ (2199/512 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (158523503/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2/5 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (0 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (2083/20000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (3943/25000 : ℝ)*pair X i i := by
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have h0 := rectangle_w1438_s0 p A d hA hpa hpb X hX hsign hratio hlower
  have h1 := rectangle_w1438_s1 p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h0 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h0 i h hih).1; nlinarith only [hh,hmain i])
  have h2 := rectangle_w1438_s2 p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h1 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h1 i h hih).1; nlinarith only [hh,hmain i])
  exact h2
end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem solution (p A d : ℝ) (hA : A ≤ 3) (hpa : (4397/1024 : ℝ) ≤ p) (hpb : p ≤ (2199/512 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (158523503/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2/5 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (0 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (2083/20000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (3943/25000 : ℝ)*pair X i i := by
  exact HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1438_b0 p A d hA hpa hpb X hX hsign hratio hlower

#print axioms solution
