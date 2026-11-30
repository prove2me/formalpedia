-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1354_b2
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T21:08:41.098742+00:00
-- url     : https://prove2.me/submissions/e95c63f5-ce27-4ab4-992b-7c6707ce6d00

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
theorem support_rectangle_w1354_s6_0 (p : ℝ) (hpa : (4313/1024 : ℝ) ≤ p) (hpb : p ≤ (2157/512 : ℝ)) (x : Fin 3 → ℝ) :
    (-2033645323/10000000000 : ℝ)*x 0 + (5412099593/10000000000 : ℝ)*x 1 + (5244960361/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2033645323/10000000000 : ℝ)^2157 ≤ (1238735261291/10000000000000 : ℝ)^1645 := by
    have hnat : (2033645323 : ℕ)^2157*10000000000000^1645 ≤ 1238735261291^1645*10000000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2033645323 10000000000 1238735261291 10000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5412099593/10000000000 : ℝ)^2157 ≤ (8941428077319/20000000000000 : ℝ)^1645 := by
    have hnat : (5412099593 : ℕ)^2157*20000000000000^1645 ≤ 8941428077319^1645*10000000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5412099593 10000000000 8941428077319 20000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5244960361/10000000000 : ℝ)^2157 ≤ (2681594186711/6250000000000 : ℝ)^1645 := by
    have hnat : (5244960361 : ℕ)^2157*6250000000000^1645 ≤ 2681594186711^1645*10000000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5244960361 10000000000 2681594186711 6250000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2157/512 : ℝ)) 2157 1645 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-2033645323/10000000000 : ℝ), (5412099593/10000000000 : ℝ), (5244960361/10000000000 : ℝ)] ![(1238735261291/10000000000000 : ℝ), (8941428077319/20000000000000 : ℝ), (2681594186711/6250000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-2033645323/10000000000 : ℝ)|^2157 ≤ (1238735261291/10000000000000 : ℝ)^1645
        have hw : |(-2033645323/10000000000 : ℝ)|=(2033645323/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5412099593/10000000000 : ℝ)|^2157 ≤ (8941428077319/20000000000000 : ℝ)^1645
        have hw : |(5412099593/10000000000 : ℝ)|=(5412099593/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5244960361/10000000000 : ℝ)|^2157 ≤ (2681594186711/6250000000000 : ℝ)^1645
        have hw : |(5244960361/10000000000 : ℝ)|=(5244960361/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1354_s6_1 (p : ℝ) (hpa : (4313/1024 : ℝ) ≤ p) (hpb : p ≤ (2157/512 : ℝ)) (x : Fin 3 → ℝ) :
    (5348791219/10000000000 : ℝ)*x 0 + (-2118794661/10000000000 : ℝ)*x 1 + (5244960381/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5348791219/10000000000 : ℝ)^2157 ≤ (8804531352729/20000000000000 : ℝ)^1645 := by
    have hnat : (5348791219 : ℕ)^2157*20000000000000^1645 ≤ 8804531352729^1645*10000000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5348791219 10000000000 8804531352729 20000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2118794661/10000000000 : ℝ)^2157 ≤ (13071836017829/100000000000000 : ℝ)^1645 := by
    have hnat : (2118794661 : ℕ)^2157*100000000000000^1645 ≤ 13071836017829^1645*10000000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2118794661 10000000000 13071836017829 100000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5244960381/10000000000 : ℝ)^2157 ≤ (8581101440381/20000000000000 : ℝ)^1645 := by
    have hnat : (5244960381 : ℕ)^2157*20000000000000^1645 ≤ 8581101440381^1645*10000000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5244960381 10000000000 8581101440381 20000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2157/512 : ℝ)) 2157 1645 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5348791219/10000000000 : ℝ), (-2118794661/10000000000 : ℝ), (5244960381/10000000000 : ℝ)] ![(8804531352729/20000000000000 : ℝ), (13071836017829/100000000000000 : ℝ), (8581101440381/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5348791219/10000000000 : ℝ)|^2157 ≤ (8804531352729/20000000000000 : ℝ)^1645
        have hw : |(5348791219/10000000000 : ℝ)|=(5348791219/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2118794661/10000000000 : ℝ)|^2157 ≤ (13071836017829/100000000000000 : ℝ)^1645
        have hw : |(-2118794661/10000000000 : ℝ)|=(2118794661/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5244960381/10000000000 : ℝ)|^2157 ≤ (8581101440381/20000000000000 : ℝ)^1645
        have hw : |(5244960381/10000000000 : ℝ)|=(5244960381/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1354_s6_2 (p : ℝ) (hpa : (4313/1024 : ℝ) ≤ p) (hpb : p ≤ (2157/512 : ℝ)) (x : Fin 3 → ℝ) :
    (5348791229/10000000000 : ℝ)*x 0 + (1311240091/2500000000 : ℝ)*x 1 + (-2118794671/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5348791229/10000000000 : ℝ)^2157 ≤ (22011328435783/50000000000000 : ℝ)^1645 := by
    have hnat : (5348791229 : ℕ)^2157*50000000000000^1645 ≤ 22011328435783^1645*10000000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5348791229 10000000000 22011328435783 50000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1311240091/2500000000 : ℝ)^2157 ≤ (8581101403911/20000000000000 : ℝ)^1645 := by
    have hnat : (1311240091 : ℕ)^2157*20000000000000^1645 ≤ 8581101403911^1645*2500000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1311240091 2500000000 8581101403911 20000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2118794671/10000000000 : ℝ)^2157 ≤ (522873443949/4000000000000 : ℝ)^1645 := by
    have hnat : (2118794671 : ℕ)^2157*4000000000000^1645 ≤ 522873443949^1645*10000000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2118794671 10000000000 522873443949 4000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2157/512 : ℝ)) 2157 1645 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5348791229/10000000000 : ℝ), (1311240091/2500000000 : ℝ), (-2118794671/10000000000 : ℝ)] ![(22011328435783/50000000000000 : ℝ), (8581101403911/20000000000000 : ℝ), (522873443949/4000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5348791229/10000000000 : ℝ)|^2157 ≤ (22011328435783/50000000000000 : ℝ)^1645
        have hw : |(5348791229/10000000000 : ℝ)|=(5348791229/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1311240091/2500000000 : ℝ)|^2157 ≤ (8581101403911/20000000000000 : ℝ)^1645
        have hw : |(1311240091/2500000000 : ℝ)|=(1311240091/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2118794671/10000000000 : ℝ)|^2157 ≤ (522873443949/4000000000000 : ℝ)^1645
        have hw : |(-2118794671/10000000000 : ℝ)|=(2118794671/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1354_s6_3 (p : ℝ) (hpa : (4313/1024 : ℝ) ≤ p) (hpb : p ≤ (2157/512 : ℝ)) (x : Fin 3 → ℝ) :
    (4323490147/10000000000 : ℝ)*x 0 + (2075490359/5000000000 : ℝ)*x 1 + (1125661803/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4323490147/10000000000 : ℝ)^2157 ≤ (8325864636403/25000000000000 : ℝ)^1645 := by
    have hnat : (4323490147 : ℕ)^2157*25000000000000^1645 ≤ 8325864636403^1645*10000000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4323490147 10000000000 8325864636403 25000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2075490359/5000000000 : ℝ)^2157 ≤ (31571962417993/100000000000000 : ℝ)^1645 := by
    have hnat : (2075490359 : ℕ)^2157*100000000000000^1645 ≤ 31571962417993^1645*5000000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2075490359 5000000000 31571962417993 100000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1125661803/2500000000 : ℝ)^2157 ≤ (35124579016901/100000000000000 : ℝ)^1645 := by
    have hnat : (1125661803 : ℕ)^2157*100000000000000^1645 ≤ 35124579016901^1645*2500000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1125661803 2500000000 35124579016901 100000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2157/512 : ℝ)) 2157 1645 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4323490147/10000000000 : ℝ), (2075490359/5000000000 : ℝ), (1125661803/2500000000 : ℝ)] ![(8325864636403/25000000000000 : ℝ), (31571962417993/100000000000000 : ℝ), (35124579016901/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4323490147/10000000000 : ℝ)|^2157 ≤ (8325864636403/25000000000000 : ℝ)^1645
        have hw : |(4323490147/10000000000 : ℝ)|=(4323490147/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2075490359/5000000000 : ℝ)|^2157 ≤ (31571962417993/100000000000000 : ℝ)^1645
        have hw : |(2075490359/5000000000 : ℝ)|=(2075490359/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1125661803/2500000000 : ℝ)|^2157 ≤ (35124579016901/100000000000000 : ℝ)^1645
        have hw : |(1125661803/2500000000 : ℝ)|=(1125661803/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1354_s6_4 (p : ℝ) (hpa : (4313/1024 : ℝ) ≤ p) (hpb : p ≤ (2157/512 : ℝ)) (x : Fin 3 → ℝ) :
    (-63551793/312500000 : ℝ)*x 0 + (262277973/500000000 : ℝ)*x 1 + (2705748703/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (63551793/312500000 : ℝ)^2157 ≤ (6193724440581/50000000000000 : ℝ)^1645 := by
    have hnat : (63551793 : ℕ)^2157*50000000000000^1645 ≤ 6193724440581^1645*312500000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      63551793 312500000 6193724440581 50000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (262277973/500000000 : ℝ)^2157 ≤ (42911933293133/100000000000000 : ℝ)^1645 := by
    have hnat : (262277973 : ℕ)^2157*100000000000000^1645 ≤ 42911933293133^1645*500000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      262277973 500000000 42911933293133 100000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2705748703/5000000000 : ℝ)^2157 ≤ (44700617809663/100000000000000 : ℝ)^1645 := by
    have hnat : (2705748703 : ℕ)^2157*100000000000000^1645 ≤ 44700617809663^1645*5000000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2705748703 5000000000 44700617809663 100000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2157/512 : ℝ)) 2157 1645 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-63551793/312500000 : ℝ), (262277973/500000000 : ℝ), (2705748703/5000000000 : ℝ)] ![(6193724440581/50000000000000 : ℝ), (42911933293133/100000000000000 : ℝ), (44700617809663/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-63551793/312500000 : ℝ)|^2157 ≤ (6193724440581/50000000000000 : ℝ)^1645
        have hw : |(-63551793/312500000 : ℝ)|=(63551793/312500000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(262277973/500000000 : ℝ)|^2157 ≤ (42911933293133/100000000000000 : ℝ)^1645
        have hw : |(262277973/500000000 : ℝ)|=(262277973/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2705748703/5000000000 : ℝ)|^2157 ≤ (44700617809663/100000000000000 : ℝ)^1645
        have hw : |(2705748703/5000000000 : ℝ)|=(2705748703/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1354_s6_5 (p : ℝ) (hpa : (4313/1024 : ℝ) ≤ p) (hpb : p ≤ (2157/512 : ℝ)) (x : Fin 3 → ℝ) :
    (5305680953/10000000000 : ℝ)*x 0 + (-1952257581/10000000000 : ℝ)*x 1 + (5411497451/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5305680953/10000000000 : ℝ)^2157 ≤ (4355799229953/10000000000000 : ℝ)^1645 := by
    have hnat : (5305680953 : ℕ)^2157*10000000000000^1645 ≤ 4355799229953^1645*10000000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5305680953 10000000000 4355799229953 10000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1952257581/10000000000 : ℝ)^2157 ≤ (11741389397207/100000000000000 : ℝ)^1645 := by
    have hnat : (1952257581 : ℕ)^2157*100000000000000^1645 ≤ 11741389397207^1645*10000000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1952257581 10000000000 11741389397207 100000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5411497451/10000000000 : ℝ)^2157 ≤ (44700618297071/100000000000000 : ℝ)^1645 := by
    have hnat : (5411497451 : ℕ)^2157*100000000000000^1645 ≤ 44700618297071^1645*10000000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5411497451 10000000000 44700618297071 100000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2157/512 : ℝ)) 2157 1645 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5305680953/10000000000 : ℝ), (-1952257581/10000000000 : ℝ), (5411497451/10000000000 : ℝ)] ![(4355799229953/10000000000000 : ℝ), (11741389397207/100000000000000 : ℝ), (44700618297071/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5305680953/10000000000 : ℝ)|^2157 ≤ (4355799229953/10000000000000 : ℝ)^1645
        have hw : |(5305680953/10000000000 : ℝ)|=(5305680953/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1952257581/10000000000 : ℝ)|^2157 ≤ (11741389397207/100000000000000 : ℝ)^1645
        have hw : |(-1952257581/10000000000 : ℝ)|=(1952257581/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5411497451/10000000000 : ℝ)|^2157 ≤ (44700618297071/100000000000000 : ℝ)^1645
        have hw : |(5411497451/10000000000 : ℝ)|=(5411497451/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1354_s6_6 (p : ℝ) (hpa : (4313/1024 : ℝ) ≤ p) (hpb : p ≤ (2157/512 : ℝ)) (x : Fin 3 → ℝ) :
    (5305680943/10000000000 : ℝ)*x 0 + (2705748747/5000000000 : ℝ)*x 1 + (-390451507/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5305680943/10000000000 : ℝ)^2157 ≤ (43557992191881/100000000000000 : ℝ)^1645 := by
    have hnat : (5305680943 : ℕ)^2157*100000000000000^1645 ≤ 43557992191881^1645*10000000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5305680943 10000000000 43557992191881 100000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2705748747/5000000000 : ℝ)^2157 ≤ (44700618762817/100000000000000 : ℝ)^1645 := by
    have hnat : (2705748747 : ℕ)^2157*100000000000000^1645 ≤ 44700618762817^1645*5000000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2705748747 5000000000 44700618762817 100000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (390451507/2000000000 : ℝ)^2157 ≤ (5870694517221/50000000000000 : ℝ)^1645 := by
    have hnat : (390451507 : ℕ)^2157*50000000000000^1645 ≤ 5870694517221^1645*2000000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      390451507 2000000000 5870694517221 50000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2157/512 : ℝ)) 2157 1645 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5305680943/10000000000 : ℝ), (2705748747/5000000000 : ℝ), (-390451507/2000000000 : ℝ)] ![(43557992191881/100000000000000 : ℝ), (44700618762817/100000000000000 : ℝ), (5870694517221/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5305680943/10000000000 : ℝ)|^2157 ≤ (43557992191881/100000000000000 : ℝ)^1645
        have hw : |(5305680943/10000000000 : ℝ)|=(5305680943/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2705748747/5000000000 : ℝ)|^2157 ≤ (44700618762817/100000000000000 : ℝ)^1645
        have hw : |(2705748747/5000000000 : ℝ)|=(2705748747/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-390451507/2000000000 : ℝ)|^2157 ≤ (5870694517221/50000000000000 : ℝ)^1645
        have hw : |(-390451507/2000000000 : ℝ)|=(390451507/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1354_s6_7 (p : ℝ) (hpa : (4313/1024 : ℝ) ≤ p) (hpb : p ≤ (2157/512 : ℝ)) (x : Fin 3 → ℝ) :
    (2161757783/5000000000 : ℝ)*x 0 + (1125346689/2500000000 : ℝ)*x 1 + (33217981/80000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2161757783/5000000000 : ℝ)^2157 ≤ (3330371528823/10000000000000 : ℝ)^1645 := by
    have hnat : (2161757783 : ℕ)^2157*10000000000000^1645 ≤ 3330371528823^1645*5000000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2161757783 5000000000 3330371528823 10000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1125346689/2500000000 : ℝ)^2157 ≤ (8777921636067/25000000000000 : ℝ)^1645 := by
    have hnat : (1125346689 : ℕ)^2157*25000000000000^1645 ≤ 8777921636067^1645*2500000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1125346689 2500000000 8777921636067 25000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (33217981/80000000 : ℝ)^2157 ≤ (31584598151723/100000000000000 : ℝ)^1645 := by
    have hnat : (33217981 : ℕ)^2157*100000000000000^1645 ≤ 31584598151723^1645*80000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      33217981 80000000 31584598151723 100000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2157/512 : ℝ)) 2157 1645 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2161757783/5000000000 : ℝ), (1125346689/2500000000 : ℝ), (33217981/80000000 : ℝ)] ![(3330371528823/10000000000000 : ℝ), (8777921636067/25000000000000 : ℝ), (31584598151723/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2161757783/5000000000 : ℝ)|^2157 ≤ (3330371528823/10000000000000 : ℝ)^1645
        have hw : |(2161757783/5000000000 : ℝ)|=(2161757783/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1125346689/2500000000 : ℝ)|^2157 ≤ (8777921636067/25000000000000 : ℝ)^1645
        have hw : |(1125346689/2500000000 : ℝ)|=(1125346689/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(33217981/80000000 : ℝ)|^2157 ≤ (31584598151723/100000000000000 : ℝ)^1645
        have hw : |(33217981/80000000 : ℝ)|=(33217981/80000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1354_s6 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4313/1024 : ℝ) ≤ p) (hpb : p ≤ (2157/512 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (155201657/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (7361/50000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (1117/10000 : ℝ)*pair X i i ≤ pair X i h) :
    (11177/100000 : ℝ)*pair X 0 0 ≤ pair X 0 1 ∧ pair X 0 1 ≤ (2943/20000 : ℝ)*pair X 0 0 := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (7361/50000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (1117/10000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (7361/50000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (1117/10000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (7361/50000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (1117/10000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (7361/50000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (1117/10000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (7361/50000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (1117/10000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (7361/50000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (1117/10000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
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
  have hpowlo : (1117/10000 : ℝ) ^ (4313/1024 : ℝ) ≤ (9783218947279793/100000000000000000000 : ℝ) := by
    have hpowers : (1117/10000 : ℝ)^4313 ≤ (9783218947279793/100000000000000000000 : ℝ)^1024 := by
      have hnat : (1117 : ℕ)^4313*100000000000000000000^1024 ≤ 9783218947279793^1024*10000^4313 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        1117 10000 9783218947279793 100000000000000000000 4313 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (1117/10000 : ℝ)) (X := (9783218947279793/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 4313 1024 (by norm_num) hpowers
    exact h
  have hpowhi : (7361/50000 : ℝ) ^ (4313/1024 : ℝ) ≤ (1252009753619217/4000000000000000000 : ℝ) := by
    have hpowers : (7361/50000 : ℝ)^4313 ≤ (1252009753619217/4000000000000000000 : ℝ)^1024 := by
      have hnat : (7361 : ℕ)^4313*4000000000000000000^1024 ≤ 1252009753619217^1024*50000^4313 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        7361 50000 1252009753619217 4000000000000000000 4313 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (7361/50000 : ℝ)) (X := (1252009753619217/4000000000000000000 : ℝ)) (by norm_num) (by norm_num) 4313 1024 (by norm_num) hpowers
    exact h
  have hcorner00 : (50009783218947279793/50000000000000000000 : ℝ) ≤ (1000046451513549/1000000000000000 : ℝ) ^ (4313/1024 : ℝ) := by
    have hpowers : (50009783218947279793/50000000000000000000 : ℝ)^1024 ≤ (1000046451513549/1000000000000000 : ℝ)^4313 := by
      have hnat : (50009783218947279793 : ℕ)^1024*1000000000000000^4313 ≤ 1000046451513549^4313*50000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50009783218947279793 50000000000000000000 1000046451513549 1000000000000000 1024 4313 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (1000046451513549/1000000000000000 : ℝ)) (X := (50009783218947279793/50000000000000000000 : ℝ)) (by norm_num) 4313 1024 (by norm_num) hpowers
    exact h
  have hcorner10 : (50020541731393880109/50000000000000000000 : ℝ) ≤ (2500243814499413/2500000000000000 : ℝ) ^ (4313/1024 : ℝ) := by
    have hpowers : (50020541731393880109/50000000000000000000 : ℝ)^1024 ≤ (2500243814499413/2500000000000000 : ℝ)^4313 := by
      have hnat : (50020541731393880109 : ℕ)^1024*2500000000000000^4313 ≤ 2500243814499413^4313*50000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50020541731393880109 50000000000000000000 2500243814499413 2500000000000000 1024 4313 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2500243814499413/2500000000000000 : ℝ)) (X := (50020541731393880109/50000000000000000000 : ℝ)) (by norm_num) 4313 1024 (by norm_num) hpowers
    exact h
  have hcorner11 : (2001252009753619217/2000000000000000000 : ℝ) ≤ (5000743000429907/5000000000000000 : ℝ) ^ (4313/1024 : ℝ) := by
    have hpowers : (2001252009753619217/2000000000000000000 : ℝ)^1024 ≤ (5000743000429907/5000000000000000 : ℝ)^4313 := by
      have hnat : (2001252009753619217 : ℕ)^1024*5000000000000000^4313 ≤ 5000743000429907^4313*2000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2001252009753619217 2000000000000000000 5000743000429907 5000000000000000 1024 4313 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5000743000429907/5000000000000000 : ℝ)) (X := (2001252009753619217/2000000000000000000 : ℝ)) (by norm_num) 4313 1024 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(9783218947279793/100000000000000000000 : ℝ) ≤ ((177551199811102807/177600000000000000 : ℝ)+2*(255371431081/177600000000000 : ℝ)*(1117/10000 : ℝ))^(4313/1024 : ℝ) := by
    rw [show (177551199811102807/177600000000000000 : ℝ)+2*(255371431081/177600000000000 : ℝ)*(1117/10000 : ℝ)=(1000046451513549/1000000000000000 : ℝ) by norm_num, show 1+2*(9783218947279793/100000000000000000000 : ℝ)=(50009783218947279793/50000000000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(1252009753619217/4000000000000000000 : ℝ)+(9783218947279793/100000000000000000000 : ℝ) ≤ ((177551199811102807/177600000000000000 : ℝ)+(255371431081/177600000000000 : ℝ)*((7361/50000 : ℝ)+(1117/10000 : ℝ)))^(4313/1024 : ℝ) := by
    rw [show (177551199811102807/177600000000000000 : ℝ)+(255371431081/177600000000000 : ℝ)*((7361/50000 : ℝ)+(1117/10000 : ℝ))=(2500243814499413/2500000000000000 : ℝ) by norm_num, show 1+(1252009753619217/4000000000000000000 : ℝ)+(9783218947279793/100000000000000000000 : ℝ)=(50020541731393880109/50000000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(1252009753619217/4000000000000000000 : ℝ) ≤ ((177551199811102807/177600000000000000 : ℝ)+2*(255371431081/177600000000000 : ℝ)*(7361/50000 : ℝ))^(4313/1024 : ℝ) := by
    rw [show (177551199811102807/177600000000000000 : ℝ)+2*(255371431081/177600000000000 : ℝ)*(7361/50000 : ℝ)=(5000743000429907/5000000000000000 : ℝ) by norm_num, show 1+2*(1252009753619217/4000000000000000000 : ℝ)=(2001252009753619217/2000000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (177551199811102807/177600000000000000 : ℝ)*(X 1 0+X 2 0)+(255371431081/177600000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4313/1024 : ℝ)) (lo := (1117/10000 : ℝ)) (hi := (7361/50000 : ℝ)) (c := (177551199811102807/177600000000000000 : ℝ)) (alpha := (255371431081/177600000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (177551199811102807/177600000000000000 : ℝ)*(X 0 1+X 2 1)+(255371431081/177600000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4313/1024 : ℝ)) (lo := (1117/10000 : ℝ)) (hi := (7361/50000 : ℝ)) (c := (177551199811102807/177600000000000000 : ℝ)) (alpha := (255371431081/177600000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (177551199811102807/177600000000000000 : ℝ)*(X 0 2+X 1 2)+(255371431081/177600000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4313/1024 : ℝ)) (lo := (1117/10000 : ℝ)) (hi := (7361/50000 : ℝ)) (c := (177551199811102807/177600000000000000 : ℝ)) (alpha := (255371431081/177600000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-2033645323/10000000000 : ℝ)*X 0 0+(5412099593/10000000000 : ℝ)*X 0 1+(5244960361/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1354_s6_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((5348791219/10000000000 : ℝ)*X 1 0+(-2118794661/10000000000 : ℝ)*X 1 1+(5244960381/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1354_s6_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((5348791229/10000000000 : ℝ)*X 2 0+(1311240091/2500000000 : ℝ)*X 2 1+(-2118794671/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1354_s6_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((4323490147/10000000000 : ℝ)*X 0 0+(2075490359/5000000000 : ℝ)*X 0 1+(1125661803/2500000000 : ℝ)*X 0 2+(4323490147/10000000000 : ℝ)*X 1 0+(2075490359/5000000000 : ℝ)*X 1 1+(1125661803/2500000000 : ℝ)*X 1 2+(4323490147/10000000000 : ℝ)*X 2 0+(2075490359/5000000000 : ℝ)*X 2 1+(1125661803/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1354_s6_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-63551793/312500000 : ℝ)*X 0 0+(262277973/500000000 : ℝ)*X 0 1+(2705748703/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1354_s6_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((5305680953/10000000000 : ℝ)*X 1 0+(-1952257581/10000000000 : ℝ)*X 1 1+(5411497451/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1354_s6_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((5305680943/10000000000 : ℝ)*X 2 0+(2705748747/5000000000 : ℝ)*X 2 1+(-390451507/2000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1354_s6_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((2161757783/5000000000 : ℝ)*X 0 0+(1125346689/2500000000 : ℝ)*X 0 1+(33217981/80000000 : ℝ)*X 0 2+(2161757783/5000000000 : ℝ)*X 1 0+(1125346689/2500000000 : ℝ)*X 1 1+(33217981/80000000 : ℝ)*X 1 2+(2161757783/5000000000 : ℝ)*X 2 0+(1125346689/2500000000 : ℝ)*X 2 1+(33217981/80000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1354_s6_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  simp only [pair0,Pi.add_apply]
  constructor
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (6196662290100047227517/2960000000000000000000000000 : ℝ) := by norm_num
    linear_combination (49118259/12500000000000 : ℝ)*(base19) + (90208563/25000000000000 : ℝ)*(base23) + (5789749/25000000000000 : ℝ)*(lower2) + (1861943/3125000000000 : ℝ)*(upper3) + (17788843/100000000000000 : ℝ)*(upper5) + (4413332626836197/100000000000000 : ℝ)*(major0) + (4413332626836197/100000000000000 : ℝ)*(major1) + (4413332626836197/100000000000000 : ℝ)*(major2) + (5983045026993943/100000000000000 : ℝ)*(sp0) + (5983052994430723/100000000000000 : ℝ)*(sp1) + (373940814158909/6250000000000 : ℝ)*(sp2) + (2843607114985101/100000000000000 : ℝ)*(sp3) + (2090095713/25000000000000 : ℝ)*(sp4) + (73148879/1562500000000 : ℝ)*(sp7) + (710902949128339/25000000000000 : ℝ)*(f.failure) + (1196610677475359/20000000000000 : ℝ)*(f.sum) + (60417962042803/8880000000000000000000000000 : ℝ)*base66 + (147354191682381979/17760000000000000000000000000000 : ℝ)*base67 + (42169693488141979/17760000000000000000000000000000 : ℝ)*base69 + (240008260905938021/17760000000000000000000000000000 : ℝ)*base72 + (26121613098077/8880000000000000000000000000 : ℝ)*base73 + (166539241614861979/17760000000000000000000000000000 : ℝ)*base75 + (177072597150578021/17760000000000000000000000000000 : ℝ)*base78 + (239557725048338021/17760000000000000000000000000000 : ℝ)*base80 + (1618683166483/8880000000000000000000000000 : ℝ)*base82 + (1/100000000000000 : ℝ)*base87 + (6542277/2500000000000000000000 : ℝ)*base90 + (6542277/2500000000000000000000 : ℝ)*base92 + (6542277/2500000000000000000000 : ℝ)*base94 + (1/100000000000000 : ℝ)*base95 + hcertificate_margin
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (1168810747517661819359271/185000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (1100002729/100000000000000 : ℝ)*(base19) + (632564723/50000000000000 : ℝ)*(base23) + (153748471/100000000000000 : ℝ)*(upper3) + (17195753/25000000000000 : ℝ)*(lower4) + (109106443/100000000000000 : ℝ)*(upper5) + (555658391407053/12500000000000 : ℝ)*(major0) + (555658391407053/12500000000000 : ℝ)*(major1) + (555658391407053/12500000000000 : ℝ)*(major2) + (4540810269/20000000000000 : ℝ)*(sp1) + (444833189/1562500000000 : ℝ)*(sp2) + (6026346119144161/100000000000000 : ℝ)*(sp4) + (6026322315090087/100000000000000 : ℝ)*(sp5) + (6026316384690619/100000000000000 : ℝ)*(sp6) + (2864187932772151/100000000000000 : ℝ)*(sp7) + (2864187932772151/100000000000000 : ℝ)*(f.failure) + (6026346119144161/100000000000000 : ℝ)*(f.sum) + (587318527331/370000000000000000000000000 : ℝ)*base65 + (5601454399109743/740000000000000000000000000000 : ℝ)*base68 + (2758886867609743/740000000000000000000000000000 : ℝ)*base70 + (1611233588949743/740000000000000000000000000000 : ℝ)*base72 + (1049059247249/370000000000000000000000000 : ℝ)*base74 + (5096609261449743/740000000000000000000000000000 : ℝ)*base76 + (5671003262849743/740000000000000000000000000000 : ℝ)*base78 + (3843441865090257/740000000000000000000000000000 : ℝ)*base79 + (2830327397651/370000000000000000000000000 : ℝ)*base81 + (38654207/10000000000000000000000 : ℝ)*base89 + (38654207/10000000000000000000000 : ℝ)*base91 + (38654207/10000000000000000000000 : ℝ)*base93 + hcertificate_margin
theorem rectangle_w1354_s6 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4313/1024 : ℝ) ≤ p) (hpb : p ≤ (2157/512 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (155201657/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (7361/50000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (1117/10000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (11177/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (2943/20000 : ℝ)*pair X i i := by
  exact frame_interval_of_base (base_rectangle_w1354_s6 p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 40000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle HlawkaSchatten.DiagonalCutoff6
theorem support_rectangle_w1354_s7_0 (p : ℝ) (hpa : (4313/1024 : ℝ) ≤ p) (hpb : p ≤ (2157/512 : ℝ)) (x : Fin 3 → ℝ) :
    (-406730159/2000000000 : ℝ)*x 0 + (338252677/625000000 : ℝ)*x 1 + (1049002721/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (406730159/2000000000 : ℝ)^2157 ≤ (12387396318179/100000000000000 : ℝ)^1645 := by
    have hnat : (406730159 : ℕ)^2157*100000000000000^1645 ≤ 12387396318179^1645*2000000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      406730159 2000000000 12387396318179 100000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (338252677/625000000 : ℝ)^2157 ≤ (4470652557127/10000000000000 : ℝ)^1645 := by
    have hnat : (338252677 : ℕ)^2157*10000000000000^1645 ≤ 4470652557127^1645*625000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      338252677 625000000 4470652557127 10000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1049002721/2000000000 : ℝ)^2157 ≤ (42906078106143/100000000000000 : ℝ)^1645 := by
    have hnat : (1049002721 : ℕ)^2157*100000000000000^1645 ≤ 42906078106143^1645*2000000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1049002721 2000000000 42906078106143 100000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2157/512 : ℝ)) 2157 1645 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-406730159/2000000000 : ℝ), (338252677/625000000 : ℝ), (1049002721/2000000000 : ℝ)] ![(12387396318179/100000000000000 : ℝ), (4470652557127/10000000000000 : ℝ), (42906078106143/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-406730159/2000000000 : ℝ)|^2157 ≤ (12387396318179/100000000000000 : ℝ)^1645
        have hw : |(-406730159/2000000000 : ℝ)|=(406730159/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(338252677/625000000 : ℝ)|^2157 ≤ (4470652557127/10000000000000 : ℝ)^1645
        have hw : |(338252677/625000000 : ℝ)|=(338252677/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1049002721/2000000000 : ℝ)|^2157 ≤ (42906078106143/100000000000000 : ℝ)^1645
        have hw : |(1049002721/2000000000 : ℝ)|=(1049002721/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1354_s7_1 (p : ℝ) (hpa : (4313/1024 : ℝ) ≤ p) (hpb : p ≤ (2157/512 : ℝ)) (x : Fin 3 → ℝ) :
    (5348776979/10000000000 : ℝ)*x 0 + (-2118743103/10000000000 : ℝ)*x 1 + (5245013593/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5348776979/10000000000 : ℝ)^2157 ≤ (220112515423/500000000000 : ℝ)^1645 := by
    have hnat : (5348776979 : ℕ)^2157*500000000000^1645 ≤ 220112515423^1645*10000000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5348776979 10000000000 220112515423 500000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2118743103/10000000000 : ℝ)^2157 ≤ (1307141893109/10000000000000 : ℝ)^1645 := by
    have hnat : (2118743103 : ℕ)^2157*10000000000000^1645 ≤ 1307141893109^1645*10000000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2118743103 10000000000 1307141893109 10000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5245013593/10000000000 : ℝ)^2157 ≤ (21453038988713/50000000000000 : ℝ)^1645 := by
    have hnat : (5245013593 : ℕ)^2157*50000000000000^1645 ≤ 21453038988713^1645*10000000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5245013593 10000000000 21453038988713 50000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2157/512 : ℝ)) 2157 1645 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5348776979/10000000000 : ℝ), (-2118743103/10000000000 : ℝ), (5245013593/10000000000 : ℝ)] ![(220112515423/500000000000 : ℝ), (1307141893109/10000000000000 : ℝ), (21453038988713/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5348776979/10000000000 : ℝ)|^2157 ≤ (220112515423/500000000000 : ℝ)^1645
        have hw : |(5348776979/10000000000 : ℝ)|=(5348776979/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2118743103/10000000000 : ℝ)|^2157 ≤ (1307141893109/10000000000000 : ℝ)^1645
        have hw : |(-2118743103/10000000000 : ℝ)|=(2118743103/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5245013593/10000000000 : ℝ)|^2157 ≤ (21453038988713/50000000000000 : ℝ)^1645
        have hw : |(5245013593/10000000000 : ℝ)|=(5245013593/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1354_s7_2 (p : ℝ) (hpa : (4313/1024 : ℝ) ≤ p) (hpb : p ≤ (2157/512 : ℝ)) (x : Fin 3 → ℝ) :
    (5348776999/10000000000 : ℝ)*x 0 + (2622506781/5000000000 : ℝ)*x 1 + (-529685779/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5348776999/10000000000 : ℝ)^2157 ≤ (44022503300441/100000000000000 : ℝ)^1645 := by
    have hnat : (5348776999 : ℕ)^2157*100000000000000^1645 ≤ 44022503300441^1645*10000000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5348776999 10000000000 44022503300441 100000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2622506781/5000000000 : ℝ)^2157 ≤ (8581215528981/20000000000000 : ℝ)^1645 := by
    have hnat : (2622506781 : ℕ)^2157*20000000000000^1645 ≤ 8581215528981^1645*5000000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2622506781 5000000000 8581215528981 20000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (529685779/2500000000 : ℝ)^2157 ≤ (2614283807251/20000000000000 : ℝ)^1645 := by
    have hnat : (529685779 : ℕ)^2157*20000000000000^1645 ≤ 2614283807251^1645*2500000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      529685779 2500000000 2614283807251 20000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2157/512 : ℝ)) 2157 1645 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5348776999/10000000000 : ℝ), (2622506781/5000000000 : ℝ), (-529685779/2500000000 : ℝ)] ![(44022503300441/100000000000000 : ℝ), (8581215528981/20000000000000 : ℝ), (2614283807251/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5348776999/10000000000 : ℝ)|^2157 ≤ (44022503300441/100000000000000 : ℝ)^1645
        have hw : |(5348776999/10000000000 : ℝ)|=(5348776999/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2622506781/5000000000 : ℝ)|^2157 ≤ (8581215528981/20000000000000 : ℝ)^1645
        have hw : |(2622506781/5000000000 : ℝ)|=(2622506781/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-529685779/2500000000 : ℝ)|^2157 ≤ (2614283807251/20000000000000 : ℝ)^1645
        have hw : |(-529685779/2500000000 : ℝ)|=(529685779/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1354_s7_3 (p : ℝ) (hpa : (4313/1024 : ℝ) ≤ p) (hpb : p ≤ (2157/512 : ℝ)) (x : Fin 3 → ℝ) :
    (2161746917/5000000000 : ℝ)*x 0 + (4151095993/10000000000 : ℝ)*x 1 + (4502531177/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2161746917/5000000000 : ℝ)^2157 ≤ (16651747892919/50000000000000 : ℝ)^1645 := by
    have hnat : (2161746917 : ℕ)^2157*50000000000000^1645 ≤ 16651747892919^1645*5000000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2161746917 5000000000 16651747892919 50000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4151095993/10000000000 : ℝ)^2157 ≤ (6314622417023/20000000000000 : ℝ)^1645 := by
    have hnat : (4151095993 : ℕ)^2157*20000000000000^1645 ≤ 6314622417023^1645*10000000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4151095993 10000000000 6314622417023 20000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4502531177/10000000000 : ℝ)^2157 ≤ (35123392115303/100000000000000 : ℝ)^1645 := by
    have hnat : (4502531177 : ℕ)^2157*100000000000000^1645 ≤ 35123392115303^1645*10000000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4502531177 10000000000 35123392115303 100000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2157/512 : ℝ)) 2157 1645 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2161746917/5000000000 : ℝ), (4151095993/10000000000 : ℝ), (4502531177/10000000000 : ℝ)] ![(16651747892919/50000000000000 : ℝ), (6314622417023/20000000000000 : ℝ), (35123392115303/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2161746917/5000000000 : ℝ)|^2157 ≤ (16651747892919/50000000000000 : ℝ)^1645
        have hw : |(2161746917/5000000000 : ℝ)|=(2161746917/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4151095993/10000000000 : ℝ)|^2157 ≤ (6314622417023/20000000000000 : ℝ)^1645
        have hw : |(4151095993/10000000000 : ℝ)|=(4151095993/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4502531177/10000000000 : ℝ)|^2157 ≤ (35123392115303/100000000000000 : ℝ)^1645
        have hw : |(4502531177/10000000000 : ℝ)|=(4502531177/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1354_s7_4 (p : ℝ) (hpa : (4313/1024 : ℝ) ≤ p) (hpb : p ≤ (2157/512 : ℝ)) (x : Fin 3 → ℝ) :
    (-2033662653/10000000000 : ℝ)*x 0 + (2622806069/5000000000 : ℝ)*x 1 + (84553771/156250000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2033662653/10000000000 : ℝ)^2157 ≤ (12387491029029/100000000000000 : ℝ)^1645 := by
    have hnat : (2033662653 : ℕ)^2157*100000000000000^1645 ≤ 12387491029029^1645*10000000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2033662653 10000000000 12387491029029 100000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2622806069/5000000000 : ℝ)^2157 ≤ (42912498360811/100000000000000 : ℝ)^1645 := by
    have hnat : (2622806069 : ℕ)^2157*100000000000000^1645 ≤ 42912498360811^1645*5000000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2622806069 5000000000 42912498360811 100000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (84553771/156250000 : ℝ)^2157 ≤ (1117500264667/2500000000000 : ℝ)^1645 := by
    have hnat : (84553771 : ℕ)^2157*2500000000000^1645 ≤ 1117500264667^1645*156250000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      84553771 156250000 1117500264667 2500000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2157/512 : ℝ)) 2157 1645 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-2033662653/10000000000 : ℝ), (2622806069/5000000000 : ℝ), (84553771/156250000 : ℝ)] ![(12387491029029/100000000000000 : ℝ), (42912498360811/100000000000000 : ℝ), (1117500264667/2500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-2033662653/10000000000 : ℝ)|^2157 ≤ (12387491029029/100000000000000 : ℝ)^1645
        have hw : |(-2033662653/10000000000 : ℝ)|=(2033662653/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2622806069/5000000000 : ℝ)|^2157 ≤ (42912498360811/100000000000000 : ℝ)^1645
        have hw : |(2622806069/5000000000 : ℝ)|=(2622806069/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(84553771/156250000 : ℝ)|^2157 ≤ (1117500264667/2500000000000 : ℝ)^1645
        have hw : |(84553771/156250000 : ℝ)|=(84553771/156250000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1354_s7_5 (p : ℝ) (hpa : (4313/1024 : ℝ) ≤ p) (hpb : p ≤ (2157/512 : ℝ)) (x : Fin 3 → ℝ) :
    (2652847651/5000000000 : ℝ)*x 0 + (-195231503/1000000000 : ℝ)*x 1 + (5411441361/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2652847651/5000000000 : ℝ)^2157 ≤ (43558146765489/100000000000000 : ℝ)^1645 := by
    have hnat : (2652847651 : ℕ)^2157*100000000000000^1645 ≤ 43558146765489^1645*5000000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2652847651 5000000000 43558146765489 100000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (195231503/1000000000 : ℝ)^2157 ≤ (2935460613091/25000000000000 : ℝ)^1645 := by
    have hnat : (195231503 : ℕ)^2157*25000000000000^1645 ≤ 2935460613091^1645*1000000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      195231503 1000000000 2935460613091 25000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5411441361/10000000000 : ℝ)^2157 ≤ (11175002692703/25000000000000 : ℝ)^1645 := by
    have hnat : (5411441361 : ℕ)^2157*25000000000000^1645 ≤ 11175002692703^1645*10000000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5411441361 10000000000 11175002692703 25000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2157/512 : ℝ)) 2157 1645 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2652847651/5000000000 : ℝ), (-195231503/1000000000 : ℝ), (5411441361/10000000000 : ℝ)] ![(43558146765489/100000000000000 : ℝ), (2935460613091/25000000000000 : ℝ), (11175002692703/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2652847651/5000000000 : ℝ)|^2157 ≤ (43558146765489/100000000000000 : ℝ)^1645
        have hw : |(2652847651/5000000000 : ℝ)|=(2652847651/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-195231503/1000000000 : ℝ)|^2157 ≤ (2935460613091/25000000000000 : ℝ)^1645
        have hw : |(-195231503/1000000000 : ℝ)|=(195231503/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5411441361/10000000000 : ℝ)|^2157 ≤ (11175002692703/25000000000000 : ℝ)^1645
        have hw : |(5411441361/10000000000 : ℝ)|=(5411441361/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1354_s7_6 (p : ℝ) (hpa : (4313/1024 : ℝ) ≤ p) (hpb : p ≤ (2157/512 : ℝ)) (x : Fin 3 → ℝ) :
    (530569521/1000000000 : ℝ)*x 0 + (2705720797/5000000000 : ℝ)*x 1 + (-390462967/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (530569521/1000000000 : ℝ)^2157 ≤ (8711629155023/20000000000000 : ℝ)^1645 := by
    have hnat : (530569521 : ℕ)^2157*20000000000000^1645 ≤ 8711629155023^1645*1000000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      530569521 1000000000 8711629155023 20000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2705720797/5000000000 : ℝ)^2157 ≤ (8940002658899/20000000000000 : ℝ)^1645 := by
    have hnat : (2705720797 : ℕ)^2157*20000000000000^1645 ≤ 8940002658899^1645*5000000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2705720797 5000000000 8940002658899 20000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (390462967/2000000000 : ℝ)^2157 ≤ (2348368182909/20000000000000 : ℝ)^1645 := by
    have hnat : (390462967 : ℕ)^2157*20000000000000^1645 ≤ 2348368182909^1645*2000000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      390462967 2000000000 2348368182909 20000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2157/512 : ℝ)) 2157 1645 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(530569521/1000000000 : ℝ), (2705720797/5000000000 : ℝ), (-390462967/2000000000 : ℝ)] ![(8711629155023/20000000000000 : ℝ), (8940002658899/20000000000000 : ℝ), (2348368182909/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(530569521/1000000000 : ℝ)|^2157 ≤ (8711629155023/20000000000000 : ℝ)^1645
        have hw : |(530569521/1000000000 : ℝ)|=(530569521/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2705720797/5000000000 : ℝ)|^2157 ≤ (8940002658899/20000000000000 : ℝ)^1645
        have hw : |(2705720797/5000000000 : ℝ)|=(2705720797/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-390462967/2000000000 : ℝ)|^2157 ≤ (2348368182909/20000000000000 : ℝ)^1645
        have hw : |(-390462967/2000000000 : ℝ)|=(390462967/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1354_s7_7 (p : ℝ) (hpa : (4313/1024 : ℝ) ≤ p) (hpb : p ≤ (2157/512 : ℝ)) (x : Fin 3 → ℝ) :
    (864703881/2000000000 : ℝ)*x 0 + (2250636071/5000000000 : ℝ)*x 1 + (2076180633/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (864703881/2000000000 : ℝ)^2157 ≤ (3330375406379/10000000000000 : ℝ)^1645 := by
    have hnat : (864703881 : ℕ)^2157*10000000000000^1645 ≤ 3330375406379^1645*2000000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      864703881 2000000000 3330375406379 10000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2250636071/5000000000 : ℝ)^2157 ≤ (3511051427993/10000000000000 : ℝ)^1645 := by
    have hnat : (2250636071 : ℕ)^2157*10000000000000^1645 ≤ 3511051427993^1645*5000000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2250636071 5000000000 3511051427993 10000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2076180633/5000000000 : ℝ)^2157 ≤ (15792865815063/50000000000000 : ℝ)^1645 := by
    have hnat : (2076180633 : ℕ)^2157*50000000000000^1645 ≤ 15792865815063^1645*5000000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2076180633 5000000000 15792865815063 50000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2157/512 : ℝ)) 2157 1645 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(864703881/2000000000 : ℝ), (2250636071/5000000000 : ℝ), (2076180633/5000000000 : ℝ)] ![(3330375406379/10000000000000 : ℝ), (3511051427993/10000000000000 : ℝ), (15792865815063/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(864703881/2000000000 : ℝ)|^2157 ≤ (3330375406379/10000000000000 : ℝ)^1645
        have hw : |(864703881/2000000000 : ℝ)|=(864703881/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2250636071/5000000000 : ℝ)|^2157 ≤ (3511051427993/10000000000000 : ℝ)^1645
        have hw : |(2250636071/5000000000 : ℝ)|=(2250636071/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2076180633/5000000000 : ℝ)|^2157 ≤ (15792865815063/50000000000000 : ℝ)^1645
        have hw : |(2076180633/5000000000 : ℝ)|=(2076180633/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1354_s7 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4313/1024 : ℝ) ≤ p) (hpb : p ≤ (2157/512 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (155201657/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2943/20000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11177/100000 : ℝ)*pair X i i ≤ pair X i h) :
    (5589/50000 : ℝ)*pair X 0 0 ≤ pair X 0 1 ∧ pair X 0 1 ≤ (7357/50000 : ℝ)*pair X 0 0 := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (2943/20000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (11177/100000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (2943/20000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (11177/100000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (2943/20000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (11177/100000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (2943/20000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (11177/100000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (2943/20000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (11177/100000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (2943/20000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (11177/100000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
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
  have hpowlo : (11177/100000 : ℝ) ^ (4313/1024 : ℝ) ≤ (306533372346477/3125000000000000000 : ℝ) := by
    have hpowers : (11177/100000 : ℝ)^4313 ≤ (306533372346477/3125000000000000000 : ℝ)^1024 := by
      have hnat : (11177 : ℕ)^4313*3125000000000000000^1024 ≤ 306533372346477^1024*100000^4313 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        11177 100000 306533372346477 3125000000000000000 4313 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (11177/100000 : ℝ)) (X := (306533372346477/3125000000000000000 : ℝ)) (by norm_num) (by norm_num) 4313 1024 (by norm_num) hpowers
    exact h
  have hpowhi : (2943/20000 : ℝ) ^ (4313/1024 : ℝ) ≤ (39047009296437/125000000000000000 : ℝ) := by
    have hpowers : (2943/20000 : ℝ)^4313 ≤ (39047009296437/125000000000000000 : ℝ)^1024 := by
      have hnat : (2943 : ℕ)^4313*125000000000000000^1024 ≤ 39047009296437^1024*20000^4313 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2943 20000 39047009296437 125000000000000000 4313 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (2943/20000 : ℝ)) (X := (39047009296437/125000000000000000 : ℝ)) (by norm_num) (by norm_num) 4313 1024 (by norm_num) hpowers
    exact h
  have hcorner00 : (1562806533372346477/1562500000000000000 : ℝ) ≤ (5000232871186781/5000000000000000 : ℝ) ^ (4313/1024 : ℝ) := by
    have hpowers : (1562806533372346477/1562500000000000000 : ℝ)^1024 ≤ (5000232871186781/5000000000000000 : ℝ)^4313 := by
      have hnat : (1562806533372346477 : ℕ)^1024*5000000000000000^4313 ≤ 5000232871186781^4313*1562500000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        1562806533372346477 1562500000000000000 5000232871186781 5000000000000000 1024 4313 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5000232871186781/5000000000000000 : ℝ)) (X := (1562806533372346477/1562500000000000000 : ℝ)) (by norm_num) 4313 1024 (by norm_num) hpowers
    exact h
  have hcorner10 : (1563141354302378701/1562500000000000000 : ℝ) ≤ (500048719242867/500000000000000 : ℝ) ^ (4313/1024 : ℝ) := by
    have hpowers : (1563141354302378701/1562500000000000000 : ℝ)^1024 ≤ (500048719242867/500000000000000 : ℝ)^4313 := by
      have hnat : (1563141354302378701 : ℕ)^1024*500000000000000^4313 ≤ 500048719242867^4313*1562500000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        1563141354302378701 1562500000000000000 500048719242867 500000000000000 1024 4313 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (500048719242867/500000000000000 : ℝ)) (X := (1563141354302378701/1562500000000000000 : ℝ)) (by norm_num) 4313 1024 (by norm_num) hpowers
    exact h
  have hcorner11 : (62539047009296437/62500000000000000 : ℝ) ≤ (5000741513670559/5000000000000000 : ℝ) ^ (4313/1024 : ℝ) := by
    have hpowers : (62539047009296437/62500000000000000 : ℝ)^1024 ≤ (5000741513670559/5000000000000000 : ℝ)^4313 := by
      have hnat : (62539047009296437 : ℕ)^1024*5000000000000000^4313 ≤ 5000741513670559^4313*62500000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        62539047009296437 62500000000000000 5000741513670559 5000000000000000 1024 4313 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5000741513670559/5000000000000000 : ℝ)) (X := (62539047009296437/62500000000000000 : ℝ)) (by norm_num) 4313 1024 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(306533372346477/3125000000000000000 : ℝ) ≤ ((2210642350152205559/2211250000000000000 : ℝ)+2*(254321241889/176900000000000 : ℝ)*(11177/100000 : ℝ))^(4313/1024 : ℝ) := by
    rw [show (2210642350152205559/2211250000000000000 : ℝ)+2*(254321241889/176900000000000 : ℝ)*(11177/100000 : ℝ)=(5000232871186781/5000000000000000 : ℝ) by norm_num, show 1+2*(306533372346477/3125000000000000000 : ℝ)=(1562806533372346477/1562500000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(39047009296437/125000000000000000 : ℝ)+(306533372346477/3125000000000000000 : ℝ) ≤ ((2210642350152205559/2211250000000000000 : ℝ)+(254321241889/176900000000000 : ℝ)*((2943/20000 : ℝ)+(11177/100000 : ℝ)))^(4313/1024 : ℝ) := by
    rw [show (2210642350152205559/2211250000000000000 : ℝ)+(254321241889/176900000000000 : ℝ)*((2943/20000 : ℝ)+(11177/100000 : ℝ))=(500048719242867/500000000000000 : ℝ) by norm_num, show 1+(39047009296437/125000000000000000 : ℝ)+(306533372346477/3125000000000000000 : ℝ)=(1563141354302378701/1562500000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(39047009296437/125000000000000000 : ℝ) ≤ ((2210642350152205559/2211250000000000000 : ℝ)+2*(254321241889/176900000000000 : ℝ)*(2943/20000 : ℝ))^(4313/1024 : ℝ) := by
    rw [show (2210642350152205559/2211250000000000000 : ℝ)+2*(254321241889/176900000000000 : ℝ)*(2943/20000 : ℝ)=(5000741513670559/5000000000000000 : ℝ) by norm_num, show 1+2*(39047009296437/125000000000000000 : ℝ)=(62539047009296437/62500000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (2210642350152205559/2211250000000000000 : ℝ)*(X 1 0+X 2 0)+(254321241889/176900000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4313/1024 : ℝ)) (lo := (11177/100000 : ℝ)) (hi := (2943/20000 : ℝ)) (c := (2210642350152205559/2211250000000000000 : ℝ)) (alpha := (254321241889/176900000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (2210642350152205559/2211250000000000000 : ℝ)*(X 0 1+X 2 1)+(254321241889/176900000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4313/1024 : ℝ)) (lo := (11177/100000 : ℝ)) (hi := (2943/20000 : ℝ)) (c := (2210642350152205559/2211250000000000000 : ℝ)) (alpha := (254321241889/176900000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (2210642350152205559/2211250000000000000 : ℝ)*(X 0 2+X 1 2)+(254321241889/176900000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4313/1024 : ℝ)) (lo := (11177/100000 : ℝ)) (hi := (2943/20000 : ℝ)) (c := (2210642350152205559/2211250000000000000 : ℝ)) (alpha := (254321241889/176900000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-406730159/2000000000 : ℝ)*X 0 0+(338252677/625000000 : ℝ)*X 0 1+(1049002721/2000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1354_s7_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((5348776979/10000000000 : ℝ)*X 1 0+(-2118743103/10000000000 : ℝ)*X 1 1+(5245013593/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1354_s7_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((5348776999/10000000000 : ℝ)*X 2 0+(2622506781/5000000000 : ℝ)*X 2 1+(-529685779/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1354_s7_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((2161746917/5000000000 : ℝ)*X 0 0+(4151095993/10000000000 : ℝ)*X 0 1+(4502531177/10000000000 : ℝ)*X 0 2+(2161746917/5000000000 : ℝ)*X 1 0+(4151095993/10000000000 : ℝ)*X 1 1+(4502531177/10000000000 : ℝ)*X 1 2+(2161746917/5000000000 : ℝ)*X 2 0+(4151095993/10000000000 : ℝ)*X 2 1+(4502531177/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1354_s7_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-2033662653/10000000000 : ℝ)*X 0 0+(2622806069/5000000000 : ℝ)*X 0 1+(84553771/156250000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1354_s7_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((2652847651/5000000000 : ℝ)*X 1 0+(-195231503/1000000000 : ℝ)*X 1 1+(5411441361/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1354_s7_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((530569521/1000000000 : ℝ)*X 2 0+(2705720797/5000000000 : ℝ)*X 2 1+(-390462967/2000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1354_s7_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((864703881/2000000000 : ℝ)*X 0 0+(2250636071/5000000000 : ℝ)*X 0 1+(2076180633/5000000000 : ℝ)*X 0 2+(864703881/2000000000 : ℝ)*X 1 0+(2250636071/5000000000 : ℝ)*X 1 1+(2076180633/5000000000 : ℝ)*X 1 2+(864703881/2000000000 : ℝ)*X 2 0+(2250636071/5000000000 : ℝ)*X 2 1+(2076180633/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1354_s7_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  simp only [pair0,Pi.add_apply]
  constructor
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (32937708646750055657403/8845000000000000000000000000 : ℝ) := by norm_num
    linear_combination (265225629/50000000000000 : ℝ)*(base19) + (264320763/50000000000000 : ℝ)*(base23) + (52383569/100000000000000 : ℝ)*(upper3) + (2588397/20000000000000 : ℝ)*(upper4) + (5567503/25000000000000 : ℝ)*(upper5) + (2208121872568239/50000000000000 : ℝ)*(major0) + (2208121872568239/50000000000000 : ℝ)*(major1) + (2208121872568239/50000000000000 : ℝ)*(major2) + (748373536606703/12500000000000 : ℝ)*(sp0) + (1197399867730147/20000000000000 : ℝ)*(sp1) + (1496749835115117/25000000000000 : ℝ)*(sp2) + (1422740434757097/50000000000000 : ℝ)*(sp3) + (1157624837/10000000000000 : ℝ)*(sp4) + (828440933/12500000000000 : ℝ)*(sp7) + (1422743748520829/50000000000000 : ℝ)*(f.failure) + (2993499934550997/50000000000000 : ℝ)*(f.sum) + (12208115148257/2211250000000000000000000000 : ℝ)*base66 + (260058344305346899/110562500000000000000000000000000 : ℝ)*base68 + (1475552485197596899/110562500000000000000000000000000 : ℝ)*base70 + (93788365807965601/110562500000000000000000000000000 : ℝ)*base71 + (27466830615183/8845000000000000000000000000 : ℝ)*base74 + (141946257908965601/110562500000000000000000000000000 : ℝ)*base75 + (644638827331528101/110562500000000000000000000000000 : ℝ)*base77 + (1942347358428596899/110562500000000000000000000000000 : ℝ)*base80 + (21997618407647/2211250000000000000000000000 : ℝ)*base82 + (1/100000000000000 : ℝ)*base86 + (59813653/5000000000000000000000 : ℝ)*base89 + (59813653/5000000000000000000000 : ℝ)*base91 + (59813653/5000000000000000000000 : ℝ)*base93 + hcertificate_margin
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (410441050997570263941154533/55281250000000000000000000000000 : ℝ) := by norm_num
    linear_combination (30361323/2000000000000 : ℝ)*(base19) + (1929910183/100000000000000 : ℝ)*(base23) + (6573687/1250000000000 : ℝ)*(lower1) + (180930039/100000000000000 : ℝ)*(upper3) + (189954761/100000000000000 : ℝ)*(lower4) + (13227673/100000000000000 : ℝ)*(upper5) + (2224076622517979/50000000000000 : ℝ)*(major0) + (2224076622517979/50000000000000 : ℝ)*(major1) + (2224076622517979/50000000000000 : ℝ)*(major2) + (195060349/1000000000000 : ℝ)*(sp2) + (3015129360136557/50000000000000 : ℝ)*(sp4) + (1507564300551741/25000000000000 : ℝ)*(sp5) + (188444915135251/3125000000000 : ℝ)*(sp6) + (2866047522312187/100000000000000 : ℝ)*(sp7) + (2866047522312187/100000000000000 : ℝ)*(f.failure) + (3015129360136557/50000000000000 : ℝ)*(f.sum) + (9648669811923/8845000000000000000000000000 : ℝ)*base66 + (1531558436639507761/110562500000000000000000000000000 : ℝ)*base67 + (660323409470992239/110562500000000000000000000000000 : ℝ)*base70 + (10500496240342554739/110562500000000000000000000000000 : ℝ)*base72 + (4007912347017/2211250000000000000000000000 : ℝ)*base74 + (4270696339155757761/110562500000000000000000000000000 : ℝ)*base75 + (1582072645101804739/110562500000000000000000000000000 : ℝ)*base78 + (80091122450742239/110562500000000000000000000000000 : ℝ)*base80 + (2898915789759/1105625000000000000000000000 : ℝ)*base81 + (1/100000000000000 : ℝ)*base87 + (93693859/10000000000000000000000 : ℝ)*base89 + (93693859/10000000000000000000000 : ℝ)*base91 + (93693859/10000000000000000000000 : ℝ)*base93 + hcertificate_margin
theorem rectangle_w1354_s7 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4313/1024 : ℝ) ≤ p) (hpb : p ≤ (2157/512 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (155201657/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2943/20000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11177/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (5589/50000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (7357/50000 : ℝ)*pair X i i := by
  exact frame_interval_of_base (base_rectangle_w1354_s7 p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 40000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle HlawkaSchatten.DiagonalCutoff6
theorem support_rectangle_w1354_box_0 (p : ℝ) (hpa : (4313/1024 : ℝ) ≤ p) (hpb : p ≤ (2157/512 : ℝ)) (x : Fin 3 → ℝ) :
    (-466835853/2500000000 : ℝ)*x 0 + (269471907/500000000 : ℝ)*x 1 + (53894383/100000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (466835853/2500000000 : ℝ)^2157 ≤ (11076319969603/100000000000000 : ℝ)^1645 := by
    have hnat : (466835853 : ℕ)^2157*100000000000000^1645 ≤ 11076319969603^1645*2500000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      466835853 2500000000 11076319969603 100000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (269471907/500000000 : ℝ)^2157 ≤ (44461839145091/100000000000000 : ℝ)^1645 := by
    have hnat : (269471907 : ℕ)^2157*100000000000000^1645 ≤ 44461839145091^1645*500000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      269471907 500000000 44461839145091 100000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (53894383/100000000 : ℝ)^2157 ≤ (5557730109487/12500000000000 : ℝ)^1645 := by
    have hnat : (53894383 : ℕ)^2157*12500000000000^1645 ≤ 5557730109487^1645*100000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      53894383 100000000 5557730109487 12500000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2157/512 : ℝ)) 2157 1645 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-466835853/2500000000 : ℝ), (269471907/500000000 : ℝ), (53894383/100000000 : ℝ)] ![(11076319969603/100000000000000 : ℝ), (44461839145091/100000000000000 : ℝ), (5557730109487/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-466835853/2500000000 : ℝ)|^2157 ≤ (11076319969603/100000000000000 : ℝ)^1645
        have hw : |(-466835853/2500000000 : ℝ)|=(466835853/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(269471907/500000000 : ℝ)|^2157 ≤ (44461839145091/100000000000000 : ℝ)^1645
        have hw : |(269471907/500000000 : ℝ)|=(269471907/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(53894383/100000000 : ℝ)|^2157 ≤ (5557730109487/12500000000000 : ℝ)^1645
        have hw : |(53894383/100000000 : ℝ)|=(53894383/100000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1354_box_1 (p : ℝ) (hpa : (4313/1024 : ℝ) ≤ p) (hpb : p ≤ (2157/512 : ℝ)) (x : Fin 3 → ℝ) :
    (528532337/1000000000 : ℝ)*x 0 + (-1005020901/5000000000 : ℝ)*x 1 + (2694719733/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (528532337/1000000000 : ℝ)^2157 ≤ (21669487719601/50000000000000 : ℝ)^1645 := by
    have hnat : (528532337 : ℕ)^2157*50000000000000^1645 ≤ 21669487719601^1645*1000000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      528532337 1000000000 21669487719601 50000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1005020901/5000000000 : ℝ)^2157 ≤ (2439834210159/20000000000000 : ℝ)^1645 := by
    have hnat : (1005020901 : ℕ)^2157*20000000000000^1645 ≤ 2439834210159^1645*5000000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1005020901 5000000000 2439834210159 20000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2694719733/5000000000 : ℝ)^2157 ≤ (22230926744569/50000000000000 : ℝ)^1645 := by
    have hnat : (2694719733 : ℕ)^2157*50000000000000^1645 ≤ 22230926744569^1645*5000000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2694719733 5000000000 22230926744569 50000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2157/512 : ℝ)) 2157 1645 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(528532337/1000000000 : ℝ), (-1005020901/5000000000 : ℝ), (2694719733/5000000000 : ℝ)] ![(21669487719601/50000000000000 : ℝ), (2439834210159/20000000000000 : ℝ), (22230926744569/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(528532337/1000000000 : ℝ)|^2157 ≤ (21669487719601/50000000000000 : ℝ)^1645
        have hw : |(528532337/1000000000 : ℝ)|=(528532337/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1005020901/5000000000 : ℝ)|^2157 ≤ (2439834210159/20000000000000 : ℝ)^1645
        have hw : |(-1005020901/5000000000 : ℝ)|=(1005020901/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2694719733/5000000000 : ℝ)|^2157 ≤ (22230926744569/50000000000000 : ℝ)^1645
        have hw : |(2694719733/5000000000 : ℝ)|=(2694719733/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1354_box_2 (p : ℝ) (hpa : (4313/1024 : ℝ) ≤ p) (hpb : p ≤ (2157/512 : ℝ)) (x : Fin 3 → ℝ) :
    (1057064781/2000000000 : ℝ)*x 0 + (2694719349/5000000000 : ℝ)*x 1 + (-502510531/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1057064781/2000000000 : ℝ)^2157 ≤ (43338981191549/100000000000000 : ℝ)^1645 := by
    have hnat : (1057064781 : ℕ)^2157*100000000000000^1645 ≤ 43338981191549^1645*2000000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1057064781 2000000000 43338981191549 100000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2694719349/5000000000 : ℝ)^2157 ≤ (22230922590637/50000000000000 : ℝ)^1645 := by
    have hnat : (2694719349 : ℕ)^2157*50000000000000^1645 ≤ 22230922590637^1645*5000000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2694719349 5000000000 22230922590637 50000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (502510531/2500000000 : ℝ)^2157 ≤ (1524896701663/12500000000000 : ℝ)^1645 := by
    have hnat : (502510531 : ℕ)^2157*12500000000000^1645 ≤ 1524896701663^1645*2500000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      502510531 2500000000 1524896701663 12500000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2157/512 : ℝ)) 2157 1645 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1057064781/2000000000 : ℝ), (2694719349/5000000000 : ℝ), (-502510531/2500000000 : ℝ)] ![(43338981191549/100000000000000 : ℝ), (22230922590637/50000000000000 : ℝ), (1524896701663/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1057064781/2000000000 : ℝ)|^2157 ≤ (43338981191549/100000000000000 : ℝ)^1645
        have hw : |(1057064781/2000000000 : ℝ)|=(1057064781/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2694719349/5000000000 : ℝ)|^2157 ≤ (22230922590637/50000000000000 : ℝ)^1645
        have hw : |(2694719349/5000000000 : ℝ)|=(2694719349/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-502510531/2500000000 : ℝ)|^2157 ≤ (1524896701663/12500000000000 : ℝ)^1645
        have hw : |(-502510531/2500000000 : ℝ)|=(502510531/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1354_box_3 (p : ℝ) (hpa : (4313/1024 : ℝ) ≤ p) (hpb : p ≤ (2157/512 : ℝ)) (x : Fin 3 → ℝ) :
    (4471403699/10000000000 : ℝ)*x 0 + (4253402197/10000000000 : ℝ)*x 1 + (850680301/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4471403699/10000000000 : ℝ)^2157 ≤ (17402669498091/50000000000000 : ℝ)^1645 := by
    have hnat : (4471403699 : ℕ)^2157*50000000000000^1645 ≤ 17402669498091^1645*10000000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4471403699 10000000000 17402669498091 50000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4253402197/10000000000 : ℝ)^2157 ≤ (16298666986619/50000000000000 : ℝ)^1645 := by
    have hnat : (4253402197 : ℕ)^2157*50000000000000^1645 ≤ 16298666986619^1645*10000000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4253402197 10000000000 16298666986619 50000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (850680301/2000000000 : ℝ)^2157 ≤ (16298663509609/50000000000000 : ℝ)^1645 := by
    have hnat : (850680301 : ℕ)^2157*50000000000000^1645 ≤ 16298663509609^1645*2000000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      850680301 2000000000 16298663509609 50000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2157/512 : ℝ)) 2157 1645 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4471403699/10000000000 : ℝ), (4253402197/10000000000 : ℝ), (850680301/2000000000 : ℝ)] ![(17402669498091/50000000000000 : ℝ), (16298666986619/50000000000000 : ℝ), (16298663509609/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4471403699/10000000000 : ℝ)|^2157 ≤ (17402669498091/50000000000000 : ℝ)^1645
        have hw : |(4471403699/10000000000 : ℝ)|=(4471403699/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4253402197/10000000000 : ℝ)|^2157 ≤ (16298666986619/50000000000000 : ℝ)^1645
        have hw : |(4253402197/10000000000 : ℝ)|=(4253402197/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(850680301/2000000000 : ℝ)|^2157 ≤ (16298663509609/50000000000000 : ℝ)^1645
        have hw : |(850680301/2000000000 : ℝ)|=(850680301/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1354_box_4 (p : ℝ) (hpa : (4313/1024 : ℝ) ≤ p) (hpb : p ≤ (2157/512 : ℝ)) (x : Fin 3 → ℝ) :
    (-220270739/1000000000 : ℝ)*x 0 + (329074177/625000000 : ℝ)*x 1 + (2632593407/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (220270739/1000000000 : ℝ)^2157 ≤ (6877405257341/50000000000000 : ℝ)^1645 := by
    have hnat : (220270739 : ℕ)^2157*50000000000000^1645 ≤ 6877405257341^1645*1000000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      220270739 1000000000 6877405257341 50000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (329074177/625000000 : ℝ)^2157 ≤ (43122594836353/100000000000000 : ℝ)^1645 := by
    have hnat : (329074177 : ℕ)^2157*100000000000000^1645 ≤ 43122594836353^1645*625000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      329074177 625000000 43122594836353 100000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2632593407/5000000000 : ℝ)^2157 ≤ (21561297321523/50000000000000 : ℝ)^1645 := by
    have hnat : (2632593407 : ℕ)^2157*50000000000000^1645 ≤ 21561297321523^1645*5000000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2632593407 5000000000 21561297321523 50000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2157/512 : ℝ)) 2157 1645 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-220270739/1000000000 : ℝ), (329074177/625000000 : ℝ), (2632593407/5000000000 : ℝ)] ![(6877405257341/50000000000000 : ℝ), (43122594836353/100000000000000 : ℝ), (21561297321523/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-220270739/1000000000 : ℝ)|^2157 ≤ (6877405257341/50000000000000 : ℝ)^1645
        have hw : |(-220270739/1000000000 : ℝ)|=(220270739/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(329074177/625000000 : ℝ)|^2157 ≤ (43122594836353/100000000000000 : ℝ)^1645
        have hw : |(329074177/625000000 : ℝ)|=(329074177/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2632593407/5000000000 : ℝ)|^2157 ≤ (21561297321523/50000000000000 : ℝ)^1645
        have hw : |(2632593407/5000000000 : ℝ)|=(2632593407/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1354_box_5 (p : ℝ) (hpa : (4313/1024 : ℝ) ≤ p) (hpb : p ≤ (2157/512 : ℝ)) (x : Fin 3 → ℝ) :
    (5372551591/10000000000 : ℝ)*x 0 + (-2059984031/10000000000 : ℝ)*x 1 + (2632593563/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5372551591/10000000000 : ℝ)^2157 ≤ (44279257502863/100000000000000 : ℝ)^1645 := by
    have hnat : (5372551591 : ℕ)^2157*100000000000000^1645 ≤ 44279257502863^1645*10000000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5372551591 10000000000 44279257502863 100000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2059984031/10000000000 : ℝ)^2157 ≤ (12598144492141/100000000000000 : ℝ)^1645 := by
    have hnat : (2059984031 : ℕ)^2157*100000000000000^1645 ≤ 12598144492141^1645*10000000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2059984031 10000000000 12598144492141 100000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2632593563/5000000000 : ℝ)^2157 ≤ (43122597993703/100000000000000 : ℝ)^1645 := by
    have hnat : (2632593563 : ℕ)^2157*100000000000000^1645 ≤ 43122597993703^1645*5000000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2632593563 5000000000 43122597993703 100000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2157/512 : ℝ)) 2157 1645 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5372551591/10000000000 : ℝ), (-2059984031/10000000000 : ℝ), (2632593563/5000000000 : ℝ)] ![(44279257502863/100000000000000 : ℝ), (12598144492141/100000000000000 : ℝ), (43122597993703/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5372551591/10000000000 : ℝ)|^2157 ≤ (44279257502863/100000000000000 : ℝ)^1645
        have hw : |(5372551591/10000000000 : ℝ)|=(5372551591/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2059984031/10000000000 : ℝ)|^2157 ≤ (12598144492141/100000000000000 : ℝ)^1645
        have hw : |(-2059984031/10000000000 : ℝ)|=(2059984031/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2632593563/5000000000 : ℝ)|^2157 ≤ (43122597993703/100000000000000 : ℝ)^1645
        have hw : |(2632593563/5000000000 : ℝ)|=(2632593563/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1354_box_6 (p : ℝ) (hpa : (4313/1024 : ℝ) ≤ p) (hpb : p ≤ (2157/512 : ℝ)) (x : Fin 3 → ℝ) :
    (5372551879/10000000000 : ℝ)*x 0 + (1316296731/2500000000 : ℝ)*x 1 + (-257497989/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5372551879/10000000000 : ℝ)^2157 ≤ (4427926061527/10000000000000 : ℝ)^1645 := by
    have hnat : (5372551879 : ℕ)^2157*10000000000000^1645 ≤ 4427926061527^1645*10000000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5372551879 10000000000 4427926061527 10000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1316296731/2500000000 : ℝ)^2157 ≤ (43122595824367/100000000000000 : ℝ)^1645 := by
    have hnat : (1316296731 : ℕ)^2157*100000000000000^1645 ≤ 43122595824367^1645*2500000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1316296731 2500000000 43122595824367 100000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (257497989/1250000000 : ℝ)^2157 ≤ (6299071768933/50000000000000 : ℝ)^1645 := by
    have hnat : (257497989 : ℕ)^2157*50000000000000^1645 ≤ 6299071768933^1645*1250000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      257497989 1250000000 6299071768933 50000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2157/512 : ℝ)) 2157 1645 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5372551879/10000000000 : ℝ), (1316296731/2500000000 : ℝ), (-257497989/1250000000 : ℝ)] ![(4427926061527/10000000000000 : ℝ), (43122595824367/100000000000000 : ℝ), (6299071768933/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5372551879/10000000000 : ℝ)|^2157 ≤ (4427926061527/10000000000000 : ℝ)^1645
        have hw : |(5372551879/10000000000 : ℝ)|=(5372551879/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1316296731/2500000000 : ℝ)|^2157 ≤ (43122595824367/100000000000000 : ℝ)^1645
        have hw : |(1316296731/2500000000 : ℝ)|=(1316296731/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-257497989/1250000000 : ℝ)|^2157 ≤ (6299071768933/50000000000000 : ℝ)^1645
        have hw : |(-257497989/1250000000 : ℝ)|=(257497989/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1354_box_7 (p : ℝ) (hpa : (4313/1024 : ℝ) ≤ p) (hpb : p ≤ (2157/512 : ℝ)) (x : Fin 3 → ℝ) :
    (260915031/625000000 : ℝ)*x 0 + (2200865069/5000000000 : ℝ)*x 1 + (4401730369/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (260915031/625000000 : ℝ)^2157 ≤ (31808135460537/100000000000000 : ℝ)^1645 := by
    have hnat : (260915031 : ℕ)^2157*100000000000000^1645 ≤ 31808135460537^1645*625000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      260915031 625000000 31808135460537 100000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2200865069/5000000000 : ℝ)^2157 ≤ (4261991386099/12500000000000 : ℝ)^1645 := by
    have hnat : (2200865069 : ℕ)^2157*12500000000000^1645 ≤ 4261991386099^1645*5000000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2200865069 5000000000 4261991386099 12500000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4401730369/10000000000 : ℝ)^2157 ≤ (4261991679381/12500000000000 : ℝ)^1645 := by
    have hnat : (4401730369 : ℕ)^2157*12500000000000^1645 ≤ 4261991679381^1645*10000000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4401730369 10000000000 4261991679381 12500000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2157/512 : ℝ)) 2157 1645 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(260915031/625000000 : ℝ), (2200865069/5000000000 : ℝ), (4401730369/10000000000 : ℝ)] ![(31808135460537/100000000000000 : ℝ), (4261991386099/12500000000000 : ℝ), (4261991679381/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(260915031/625000000 : ℝ)|^2157 ≤ (31808135460537/100000000000000 : ℝ)^1645
        have hw : |(260915031/625000000 : ℝ)|=(260915031/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2200865069/5000000000 : ℝ)|^2157 ≤ (4261991386099/12500000000000 : ℝ)^1645
        have hw : |(2200865069/5000000000 : ℝ)|=(2200865069/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4401730369/10000000000 : ℝ)|^2157 ≤ (4261991679381/12500000000000 : ℝ)^1645
        have hw : |(4401730369/10000000000 : ℝ)|=(4401730369/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1354_box_8 (p : ℝ) (hpa : (4313/1024 : ℝ) ≤ p) (hpb : p ≤ (2157/512 : ℝ)) (x : Fin 3 → ℝ) :
    (-533062581/2500000000 : ℝ)*x 0 + (80931139/156250000 : ℝ)*x 1 + (5403451729/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (533062581/2500000000 : ℝ)^2157 ≤ (6590397801969/50000000000000 : ℝ)^1645 := by
    have hnat : (533062581 : ℕ)^2157*50000000000000^1645 ≤ 6590397801969^1645*2500000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      533062581 2500000000 6590397801969 50000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (80931139/156250000 : ℝ)^2157 ≤ (42205711485267/100000000000000 : ℝ)^1645 := by
    have hnat : (80931139 : ℕ)^2157*100000000000000^1645 ≤ 42205711485267^1645*156250000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      80931139 156250000 42205711485267 100000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5403451729/10000000000 : ℝ)^2157 ≤ (22306746446489/50000000000000 : ℝ)^1645 := by
    have hnat : (5403451729 : ℕ)^2157*50000000000000^1645 ≤ 22306746446489^1645*10000000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5403451729 10000000000 22306746446489 50000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2157/512 : ℝ)) 2157 1645 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-533062581/2500000000 : ℝ), (80931139/156250000 : ℝ), (5403451729/10000000000 : ℝ)] ![(6590397801969/50000000000000 : ℝ), (42205711485267/100000000000000 : ℝ), (22306746446489/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-533062581/2500000000 : ℝ)|^2157 ≤ (6590397801969/50000000000000 : ℝ)^1645
        have hw : |(-533062581/2500000000 : ℝ)|=(533062581/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(80931139/156250000 : ℝ)|^2157 ≤ (42205711485267/100000000000000 : ℝ)^1645
        have hw : |(80931139/156250000 : ℝ)|=(80931139/156250000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5403451729/10000000000 : ℝ)|^2157 ≤ (22306746446489/50000000000000 : ℝ)^1645
        have hw : |(5403451729/10000000000 : ℝ)|=(5403451729/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1354_box_9 (p : ℝ) (hpa : (4313/1024 : ℝ) ≤ p) (hpb : p ≤ (2157/512 : ℝ)) (x : Fin 3 → ℝ) :
    (164858767/312500000 : ℝ)*x 0 + (-62633659/312500000 : ℝ)*x 1 + (5403453223/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (164858767/312500000 : ℝ)^2157 ≤ (43233175555727/100000000000000 : ℝ)^1645 := by
    have hnat : (164858767 : ℕ)^2157*100000000000000^1645 ≤ 43233175555727^1645*312500000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      164858767 312500000 43233175555727 100000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (62633659/312500000 : ℝ)^2157 ≤ (2430663072121/20000000000000 : ℝ)^1645 := by
    have hnat : (62633659 : ℕ)^2157*20000000000000^1645 ≤ 2430663072121^1645*312500000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      62633659 312500000 2430663072121 20000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5403453223/10000000000 : ℝ)^2157 ≤ (22306754533719/50000000000000 : ℝ)^1645 := by
    have hnat : (5403453223 : ℕ)^2157*50000000000000^1645 ≤ 22306754533719^1645*10000000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5403453223 10000000000 22306754533719 50000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2157/512 : ℝ)) 2157 1645 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(164858767/312500000 : ℝ), (-62633659/312500000 : ℝ), (5403453223/10000000000 : ℝ)] ![(43233175555727/100000000000000 : ℝ), (2430663072121/20000000000000 : ℝ), (22306754533719/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(164858767/312500000 : ℝ)|^2157 ≤ (43233175555727/100000000000000 : ℝ)^1645
        have hw : |(164858767/312500000 : ℝ)|=(164858767/312500000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-62633659/312500000 : ℝ)|^2157 ≤ (2430663072121/20000000000000 : ℝ)^1645
        have hw : |(-62633659/312500000 : ℝ)|=(62633659/312500000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5403453223/10000000000 : ℝ)|^2157 ≤ (22306754533719/50000000000000 : ℝ)^1645
        have hw : |(5403453223/10000000000 : ℝ)|=(5403453223/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1354_box_10 (p : ℝ) (hpa : (4313/1024 : ℝ) ≤ p) (hpb : p ≤ (2157/512 : ℝ)) (x : Fin 3 → ℝ) :
    (1055096131/2000000000 : ℝ)*x 0 + (5403453157/10000000000 : ℝ)*x 1 + (-501069257/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1055096131/2000000000 : ℝ)^2157 ≤ (1351036773391/3125000000000 : ℝ)^1645 := by
    have hnat : (1055096131 : ℕ)^2157*3125000000000^1645 ≤ 1351036773391^1645*2000000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1055096131 2000000000 1351036773391 3125000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5403453157/10000000000 : ℝ)^2157 ≤ (5576688544113/12500000000000 : ℝ)^1645 := by
    have hnat : (5403453157 : ℕ)^2157*12500000000000^1645 ≤ 5576688544113^1645*10000000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5403453157 10000000000 5576688544113 12500000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (501069257/2500000000 : ℝ)^2157 ≤ (2430662976709/20000000000000 : ℝ)^1645 := by
    have hnat : (501069257 : ℕ)^2157*20000000000000^1645 ≤ 2430662976709^1645*2500000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      501069257 2500000000 2430662976709 20000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2157/512 : ℝ)) 2157 1645 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1055096131/2000000000 : ℝ), (5403453157/10000000000 : ℝ), (-501069257/2500000000 : ℝ)] ![(1351036773391/3125000000000 : ℝ), (5576688544113/12500000000000 : ℝ), (2430662976709/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1055096131/2000000000 : ℝ)|^2157 ≤ (1351036773391/3125000000000 : ℝ)^1645
        have hw : |(1055096131/2000000000 : ℝ)|=(1055096131/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5403453157/10000000000 : ℝ)|^2157 ≤ (5576688544113/12500000000000 : ℝ)^1645
        have hw : |(5403453157/10000000000 : ℝ)|=(5403453157/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-501069257/2500000000 : ℝ)|^2157 ≤ (2430662976709/20000000000000 : ℝ)^1645
        have hw : |(-501069257/2500000000 : ℝ)|=(501069257/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1354_box_11 (p : ℝ) (hpa : (4313/1024 : ℝ) ≤ p) (hpb : p ≤ (2157/512 : ℝ)) (x : Fin 3 → ℝ) :
    (180172713/400000000 : ℝ)*x 0 + (1059164421/2500000000 : ℝ)*x 1 + (4236657073/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (180172713/400000000 : ℝ)^2157 ≤ (35141668478477/100000000000000 : ℝ)^1645 := by
    have hnat : (180172713 : ℕ)^2157*100000000000000^1645 ≤ 35141668478477^1645*400000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      180172713 400000000 35141668478477 100000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1059164421/2500000000 : ℝ)^2157 ≤ (4053646102707/12500000000000 : ℝ)^1645 := by
    have hnat : (1059164421 : ℕ)^2157*12500000000000^1645 ≤ 4053646102707^1645*2500000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1059164421 2500000000 4053646102707 12500000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4236657073/10000000000 : ℝ)^2157 ≤ (32429162689151/100000000000000 : ℝ)^1645 := by
    have hnat : (4236657073 : ℕ)^2157*100000000000000^1645 ≤ 32429162689151^1645*10000000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4236657073 10000000000 32429162689151 100000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2157/512 : ℝ)) 2157 1645 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(180172713/400000000 : ℝ), (1059164421/2500000000 : ℝ), (4236657073/10000000000 : ℝ)] ![(35141668478477/100000000000000 : ℝ), (4053646102707/12500000000000 : ℝ), (32429162689151/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(180172713/400000000 : ℝ)|^2157 ≤ (35141668478477/100000000000000 : ℝ)^1645
        have hw : |(180172713/400000000 : ℝ)|=(180172713/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1059164421/2500000000 : ℝ)|^2157 ≤ (4053646102707/12500000000000 : ℝ)^1645
        have hw : |(1059164421/2500000000 : ℝ)|=(1059164421/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4236657073/10000000000 : ℝ)|^2157 ≤ (32429162689151/100000000000000 : ℝ)^1645
        have hw : |(4236657073/10000000000 : ℝ)|=(4236657073/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1354_box_12 (p : ℝ) (hpa : (4313/1024 : ℝ) ≤ p) (hpb : p ≤ (2157/512 : ℝ)) (x : Fin 3 → ℝ) :
    (-1938114589/10000000000 : ℝ)*x 0 + (2736427277/5000000000 : ℝ)*x 1 + (525410791/1000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1938114589/10000000000 : ℝ)^2157 ≤ (1453747648473/12500000000000 : ℝ)^1645 := by
    have hnat : (1938114589 : ℕ)^2157*12500000000000^1645 ≤ 1453747648473^1645*10000000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1938114589 10000000000 1453747648473 12500000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2736427277/5000000000 : ℝ)^2157 ≤ (2268318234043/5000000000000 : ℝ)^1645 := by
    have hnat : (2736427277 : ℕ)^2157*5000000000000^1645 ≤ 2268318234043^1645*5000000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2736427277 5000000000 2268318234043 5000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (525410791/1000000000 : ℝ)^2157 ≤ (43003654122391/100000000000000 : ℝ)^1645 := by
    have hnat : (525410791 : ℕ)^2157*100000000000000^1645 ≤ 43003654122391^1645*1000000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      525410791 1000000000 43003654122391 100000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2157/512 : ℝ)) 2157 1645 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1938114589/10000000000 : ℝ), (2736427277/5000000000 : ℝ), (525410791/1000000000 : ℝ)] ![(1453747648473/12500000000000 : ℝ), (2268318234043/5000000000000 : ℝ), (43003654122391/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1938114589/10000000000 : ℝ)|^2157 ≤ (1453747648473/12500000000000 : ℝ)^1645
        have hw : |(-1938114589/10000000000 : ℝ)|=(1938114589/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2736427277/5000000000 : ℝ)|^2157 ≤ (2268318234043/5000000000000 : ℝ)^1645
        have hw : |(2736427277/5000000000 : ℝ)|=(2736427277/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(525410791/1000000000 : ℝ)|^2157 ≤ (43003654122391/100000000000000 : ℝ)^1645
        have hw : |(525410791/1000000000 : ℝ)|=(525410791/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1354_box_13 (p : ℝ) (hpa : (4313/1024 : ℝ) ≤ p) (hpb : p ≤ (2157/512 : ℝ)) (x : Fin 3 → ℝ) :
    (1345081859/2500000000 : ℝ)*x 0 + (-516083469/2500000000 : ℝ)*x 1 + (5254107743/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1345081859/2500000000 : ℝ)^2157 ≤ (5545413719239/12500000000000 : ℝ)^1645 := by
    have hnat : (1345081859 : ℕ)^2157*12500000000000^1645 ≤ 5545413719239^1645*2500000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1345081859 2500000000 5545413719239 12500000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (516083469/2500000000 : ℝ)^2157 ≤ (6316518949647/50000000000000 : ℝ)^1645 := by
    have hnat : (516083469 : ℕ)^2157*50000000000000^1645 ≤ 6316518949647^1645*2500000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      516083469 2500000000 6316518949647 50000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5254107743/10000000000 : ℝ)^2157 ≤ (8600730466021/20000000000000 : ℝ)^1645 := by
    have hnat : (5254107743 : ℕ)^2157*20000000000000^1645 ≤ 8600730466021^1645*10000000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5254107743 10000000000 8600730466021 20000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2157/512 : ℝ)) 2157 1645 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1345081859/2500000000 : ℝ), (-516083469/2500000000 : ℝ), (5254107743/10000000000 : ℝ)] ![(5545413719239/12500000000000 : ℝ), (6316518949647/50000000000000 : ℝ), (8600730466021/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1345081859/2500000000 : ℝ)|^2157 ≤ (5545413719239/12500000000000 : ℝ)^1645
        have hw : |(1345081859/2500000000 : ℝ)|=(1345081859/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-516083469/2500000000 : ℝ)|^2157 ≤ (6316518949647/50000000000000 : ℝ)^1645
        have hw : |(-516083469/2500000000 : ℝ)|=(516083469/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5254107743/10000000000 : ℝ)|^2157 ≤ (8600730466021/20000000000000 : ℝ)^1645
        have hw : |(5254107743/10000000000 : ℝ)|=(5254107743/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1354_box_14 (p : ℝ) (hpa : (4313/1024 : ℝ) ≤ p) (hpb : p ≤ (2157/512 : ℝ)) (x : Fin 3 → ℝ) :
    (2690163647/5000000000 : ℝ)*x 0 + (5254107949/10000000000 : ℝ)*x 1 + (-64510431/312500000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2690163647/5000000000 : ℝ)^2157 ≤ (44363308218631/100000000000000 : ℝ)^1645 := by
    have hnat : (2690163647 : ℕ)^2157*100000000000000^1645 ≤ 44363308218631^1645*5000000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2690163647 5000000000 44363308218631 100000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5254107949/10000000000 : ℝ)^2157 ≤ (10750913635237/25000000000000 : ℝ)^1645 := by
    have hnat : (5254107949 : ℕ)^2157*25000000000000^1645 ≤ 10750913635237^1645*10000000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5254107949 10000000000 10750913635237 25000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (64510431/312500000 : ℝ)^2157 ≤ (2526607445049/20000000000000 : ℝ)^1645 := by
    have hnat : (64510431 : ℕ)^2157*20000000000000^1645 ≤ 2526607445049^1645*312500000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      64510431 312500000 2526607445049 20000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2157/512 : ℝ)) 2157 1645 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2690163647/5000000000 : ℝ), (5254107949/10000000000 : ℝ), (-64510431/312500000 : ℝ)] ![(44363308218631/100000000000000 : ℝ), (10750913635237/25000000000000 : ℝ), (2526607445049/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2690163647/5000000000 : ℝ)|^2157 ≤ (44363308218631/100000000000000 : ℝ)^1645
        have hw : |(2690163647/5000000000 : ℝ)|=(2690163647/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5254107949/10000000000 : ℝ)|^2157 ≤ (10750913635237/25000000000000 : ℝ)^1645
        have hw : |(5254107949/10000000000 : ℝ)|=(5254107949/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-64510431/312500000 : ℝ)|^2157 ≤ (2526607445049/20000000000000 : ℝ)^1645
        have hw : |(-64510431/312500000 : ℝ)|=(64510431/312500000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1354_box_15 (p : ℝ) (hpa : (4313/1024 : ℝ) ≤ p) (hpb : p ≤ (2157/512 : ℝ)) (x : Fin 3 → ℝ) :
    (2073865621/5000000000 : ℝ)*x 0 + (551868181/1250000000 : ℝ)*x 1 + (2207472689/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2073865621/5000000000 : ℝ)^2157 ≤ (31539558649779/100000000000000 : ℝ)^1645 := by
    have hnat : (2073865621 : ℕ)^2157*100000000000000^1645 ≤ 31539558649779^1645*5000000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2073865621 5000000000 31539558649779 100000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (551868181/1250000000 : ℝ)^2157 ≤ (17115110512333/50000000000000 : ℝ)^1645 := by
    have hnat : (551868181 : ℕ)^2157*50000000000000^1645 ≤ 17115110512333^1645*1250000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      551868181 1250000000 17115110512333 50000000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2207472689/5000000000 : ℝ)^2157 ≤ (4278777539127/12500000000000 : ℝ)^1645 := by
    have hnat : (2207472689 : ℕ)^2157*12500000000000^1645 ≤ 4278777539127^1645*5000000000^2157 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2207472689 5000000000 4278777539127 12500000000000 2157 1645 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2157/512 : ℝ)) 2157 1645 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2073865621/5000000000 : ℝ), (551868181/1250000000 : ℝ), (2207472689/5000000000 : ℝ)] ![(31539558649779/100000000000000 : ℝ), (17115110512333/50000000000000 : ℝ), (4278777539127/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2073865621/5000000000 : ℝ)|^2157 ≤ (31539558649779/100000000000000 : ℝ)^1645
        have hw : |(2073865621/5000000000 : ℝ)|=(2073865621/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(551868181/1250000000 : ℝ)|^2157 ≤ (17115110512333/50000000000000 : ℝ)^1645
        have hw : |(551868181/1250000000 : ℝ)|=(551868181/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2207472689/5000000000 : ℝ)|^2157 ≤ (4278777539127/12500000000000 : ℝ)^1645
        have hw : |(2207472689/5000000000 : ℝ)|=(2207472689/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1354_box (p A d : ℝ) (hA : A ≤ 3) (hpa : (4313/1024 : ℝ) ≤ p) (hpb : p ≤ (2157/512 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (155201657/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (7357/50000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (5589/50000 : ℝ)*pair X i i ≤ pair X i h) :
    -(3143/5000 : ℝ) ≤ X 0 0 ∧ X 0 0 ≤ -(11793/20000 : ℝ) ∧ (10003/12500 : ℝ) ≤ X 0 1 ∧ X 0 1 ≤ (84399/100000 : ℝ) := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (7357/50000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (5589/50000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (7357/50000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (5589/50000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (7357/50000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (5589/50000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (7357/50000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (5589/50000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (7357/50000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (5589/50000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (7357/50000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (5589/50000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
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
  have hpowlo : (5589/50000 : ℝ) ^ (4313/1024 : ℝ) ≤ (196255297440663/2000000000000000000 : ℝ) := by
    have hpowers : (5589/50000 : ℝ)^4313 ≤ (196255297440663/2000000000000000000 : ℝ)^1024 := by
      have hnat : (5589 : ℕ)^4313*2000000000000000000^1024 ≤ 196255297440663^1024*50000^4313 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        5589 50000 196255297440663 2000000000000000000 4313 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (5589/50000 : ℝ)) (X := (196255297440663/2000000000000000000 : ℝ)) (by norm_num) (by norm_num) 4313 1024 (by norm_num) hpowers
    exact h
  have hpowhi : (7357/50000 : ℝ) ^ (4313/1024 : ℝ) ≤ (15614333594227517/50000000000000000000 : ℝ) := by
    have hpowers : (7357/50000 : ℝ)^4313 ≤ (15614333594227517/50000000000000000000 : ℝ)^1024 := by
      have hnat : (7357 : ℕ)^4313*50000000000000000000^1024 ≤ 15614333594227517^1024*50000^4313 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        7357 50000 15614333594227517 50000000000000000000 4313 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (7357/50000 : ℝ)) (X := (15614333594227517/50000000000000000000 : ℝ)) (by norm_num) (by norm_num) 4313 1024 (by norm_num) hpowers
    exact h
  have hcorner00 : (1000196255297440663/1000000000000000000 : ℝ) ≤ (2000093183578979/2000000000000000 : ℝ) ^ (4313/1024 : ℝ) := by
    have hpowers : (1000196255297440663/1000000000000000000 : ℝ)^1024 ≤ (2000093183578979/2000000000000000 : ℝ)^4313 := by
      have hnat : (1000196255297440663 : ℕ)^1024*2000000000000000^4313 ≤ 2000093183578979^4313*1000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        1000196255297440663 1000000000000000000 2000093183578979 2000000000000000 1024 4313 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2000093183578979/2000000000000000 : ℝ)) (X := (1000196255297440663/1000000000000000000 : ℝ)) (by norm_num) 4313 1024 (by norm_num) hpowers
    exact h
  have hcorner10 : (12505130179007561023/12500000000000000000 : ℝ) ≤ (500048713020457/500000000000000 : ℝ) ^ (4313/1024 : ℝ) := by
    have hpowers : (12505130179007561023/12500000000000000000 : ℝ)^1024 ≤ (500048713020457/500000000000000 : ℝ)^4313 := by
      have hnat : (12505130179007561023 : ℕ)^1024*500000000000000^4313 ≤ 500048713020457^4313*12500000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        12505130179007561023 12500000000000000000 500048713020457 500000000000000 1024 4313 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (500048713020457/500000000000000 : ℝ)) (X := (12505130179007561023/12500000000000000000 : ℝ)) (by norm_num) 4313 1024 (by norm_num) hpowers
    exact h
  have hcorner11 : (25015614333594227517/25000000000000000000 : ℝ) ≤ (2000296520584677/2000000000000000 : ℝ) ^ (4313/1024 : ℝ) := by
    have hpowers : (25015614333594227517/25000000000000000000 : ℝ)^1024 ≤ (2000296520584677/2000000000000000 : ℝ)^4313 := by
      have hnat : (25015614333594227517 : ℕ)^1024*2000000000000000^4313 ≤ 2000296520584677^4313*25000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        25015614333594227517 25000000000000000000 2000296520584677 2000000000000000 1024 4313 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2000296520584677/2000000000000000 : ℝ)) (X := (25015614333594227517/25000000000000000000 : ℝ)) (by norm_num) 4313 1024 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(196255297440663/2000000000000000000 : ℝ) ≤ ((2828022638434231/2828800000000000 : ℝ)+2*(101668502849/70720000000000 : ℝ)*(5589/50000 : ℝ))^(4313/1024 : ℝ) := by
    rw [show (2828022638434231/2828800000000000 : ℝ)+2*(101668502849/70720000000000 : ℝ)*(5589/50000 : ℝ)=(2000093183578979/2000000000000000 : ℝ) by norm_num, show 1+2*(196255297440663/2000000000000000000 : ℝ)=(1000196255297440663/1000000000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(15614333594227517/50000000000000000000 : ℝ)+(196255297440663/2000000000000000000 : ℝ) ≤ ((2828022638434231/2828800000000000 : ℝ)+(101668502849/70720000000000 : ℝ)*((7357/50000 : ℝ)+(5589/50000 : ℝ)))^(4313/1024 : ℝ) := by
    rw [show (2828022638434231/2828800000000000 : ℝ)+(101668502849/70720000000000 : ℝ)*((7357/50000 : ℝ)+(5589/50000 : ℝ))=(500048713020457/500000000000000 : ℝ) by norm_num, show 1+(15614333594227517/50000000000000000000 : ℝ)+(196255297440663/2000000000000000000 : ℝ)=(12505130179007561023/12500000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(15614333594227517/50000000000000000000 : ℝ) ≤ ((2828022638434231/2828800000000000 : ℝ)+2*(101668502849/70720000000000 : ℝ)*(7357/50000 : ℝ))^(4313/1024 : ℝ) := by
    rw [show (2828022638434231/2828800000000000 : ℝ)+2*(101668502849/70720000000000 : ℝ)*(7357/50000 : ℝ)=(2000296520584677/2000000000000000 : ℝ) by norm_num, show 1+2*(15614333594227517/50000000000000000000 : ℝ)=(25015614333594227517/25000000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (2828022638434231/2828800000000000 : ℝ)*(X 1 0+X 2 0)+(101668502849/70720000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4313/1024 : ℝ)) (lo := (5589/50000 : ℝ)) (hi := (7357/50000 : ℝ)) (c := (2828022638434231/2828800000000000 : ℝ)) (alpha := (101668502849/70720000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (2828022638434231/2828800000000000 : ℝ)*(X 0 1+X 2 1)+(101668502849/70720000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4313/1024 : ℝ)) (lo := (5589/50000 : ℝ)) (hi := (7357/50000 : ℝ)) (c := (2828022638434231/2828800000000000 : ℝ)) (alpha := (101668502849/70720000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (2828022638434231/2828800000000000 : ℝ)*(X 0 2+X 1 2)+(101668502849/70720000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4313/1024 : ℝ)) (lo := (5589/50000 : ℝ)) (hi := (7357/50000 : ℝ)) (c := (2828022638434231/2828800000000000 : ℝ)) (alpha := (101668502849/70720000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-466835853/2500000000 : ℝ)*X 0 0+(269471907/500000000 : ℝ)*X 0 1+(53894383/100000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1354_box_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((528532337/1000000000 : ℝ)*X 1 0+(-1005020901/5000000000 : ℝ)*X 1 1+(2694719733/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1354_box_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((1057064781/2000000000 : ℝ)*X 2 0+(2694719349/5000000000 : ℝ)*X 2 1+(-502510531/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1354_box_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((4471403699/10000000000 : ℝ)*X 0 0+(4253402197/10000000000 : ℝ)*X 0 1+(850680301/2000000000 : ℝ)*X 0 2+(4471403699/10000000000 : ℝ)*X 1 0+(4253402197/10000000000 : ℝ)*X 1 1+(850680301/2000000000 : ℝ)*X 1 2+(4471403699/10000000000 : ℝ)*X 2 0+(4253402197/10000000000 : ℝ)*X 2 1+(850680301/2000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1354_box_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-220270739/1000000000 : ℝ)*X 0 0+(329074177/625000000 : ℝ)*X 0 1+(2632593407/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1354_box_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((5372551591/10000000000 : ℝ)*X 1 0+(-2059984031/10000000000 : ℝ)*X 1 1+(2632593563/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1354_box_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((5372551879/10000000000 : ℝ)*X 2 0+(1316296731/2500000000 : ℝ)*X 2 1+(-257497989/1250000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1354_box_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((260915031/625000000 : ℝ)*X 0 0+(2200865069/5000000000 : ℝ)*X 0 1+(4401730369/10000000000 : ℝ)*X 0 2+(260915031/625000000 : ℝ)*X 1 0+(2200865069/5000000000 : ℝ)*X 1 1+(4401730369/10000000000 : ℝ)*X 1 2+(260915031/625000000 : ℝ)*X 2 0+(2200865069/5000000000 : ℝ)*X 2 1+(4401730369/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1354_box_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp8 : ((-533062581/2500000000 : ℝ)*X 0 0+(80931139/156250000 : ℝ)*X 0 1+(5403451729/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1354_box_8 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp9 : ((164858767/312500000 : ℝ)*X 1 0+(-62633659/312500000 : ℝ)*X 1 1+(5403453223/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1354_box_9 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp10 : ((1055096131/2000000000 : ℝ)*X 2 0+(5403453157/10000000000 : ℝ)*X 2 1+(-501069257/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1354_box_10 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp11 : ((180172713/400000000 : ℝ)*X 0 0+(1059164421/2500000000 : ℝ)*X 0 1+(4236657073/10000000000 : ℝ)*X 0 2+(180172713/400000000 : ℝ)*X 1 0+(1059164421/2500000000 : ℝ)*X 1 1+(4236657073/10000000000 : ℝ)*X 1 2+(180172713/400000000 : ℝ)*X 2 0+(1059164421/2500000000 : ℝ)*X 2 1+(4236657073/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1354_box_11 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp12 : ((-1938114589/10000000000 : ℝ)*X 0 0+(2736427277/5000000000 : ℝ)*X 0 1+(525410791/1000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1354_box_12 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp13 : ((1345081859/2500000000 : ℝ)*X 1 0+(-516083469/2500000000 : ℝ)*X 1 1+(5254107743/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1354_box_13 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp14 : ((2690163647/5000000000 : ℝ)*X 2 0+(5254107949/10000000000 : ℝ)*X 2 1+(-64510431/312500000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1354_box_14 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp15 : ((2073865621/5000000000 : ℝ)*X 0 0+(551868181/1250000000 : ℝ)*X 0 1+(2207472689/5000000000 : ℝ)*X 0 2+(2073865621/5000000000 : ℝ)*X 1 0+(551868181/1250000000 : ℝ)*X 1 1+(2207472689/5000000000 : ℝ)*X 1 2+(2073865621/5000000000 : ℝ)*X 2 0+(551868181/1250000000 : ℝ)*X 2 1+(2207472689/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1354_box_15 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  refine ⟨?_,?_,?_,?_⟩
  ·
    have hcertificate_margin : (-3143/5000 : ℝ) ≤ (-11113240589598777480055366953/17680000000000000000000000000 : ℝ) := by norm_num
    linear_combination (63499553/100000000000000 : ℝ)*(upper0) + (8302311/50000000000000 : ℝ)*(lower1) + (46595069/50000000000000 : ℝ)*(lower2) + (5859007/25000000000000 : ℝ)*(lower3) + (733513776499839/25000000000000 : ℝ)*(major0) + (733513776499839/25000000000000 : ℝ)*(major1) + (733513776499839/25000000000000 : ℝ)*(major2) + (1298126021/100000000000000 : ℝ)*(sp3) + (399858353703353/10000000000000 : ℝ)*(sp4) + (3998464769398641/100000000000000 : ℝ)*(sp5) + (1999246508679329/50000000000000 : ℝ)*(sp6) + (945238971026663/50000000000000 : ℝ)*(sp7) + (118767634889/100000000000000 : ℝ)*(sp13) + (90519674873/100000000000000 : ℝ)*(sp14) + (945239620089673/50000000000000 : ℝ)*(f.failure) + (399858353703353/10000000000000 : ℝ)*(f.sum) + (3874731991389/884000000000000000000000000 : ℝ)*base66 + (12173237249951/70720000000000000000000000000 : ℝ)*base68 + (391658596441569/70720000000000000000000000000 : ℝ)*base69 + (301167669001951/70720000000000000000000000000 : ℝ)*base72 + (1838394511849/884000000000000000000000000 : ℝ)*base74 + (217599003536991/70720000000000000000000000000 : ℝ)*base76 + (437473369350431/70720000000000000000000000000 : ℝ)*base78 + (418542839966431/70720000000000000000000000000 : ℝ)*base80 + (2930524799203/884000000000000000000000000 : ℝ)*base81 + (1/100000000000000 : ℝ)*base87 + (61811839/5000000000000000000000 : ℝ)*base90 + (61811839/5000000000000000000000 : ℝ)*base92 + (61811839/5000000000000000000000 : ℝ)*base94 + (1/100000000000000 : ℝ)*base95 + hcertificate_margin
  ·
    have hcertificate_margin : (11793/20000 : ℝ) ≤ (41701478026811924939739795189/70720000000000000000000000000 : ℝ) := by norm_num
    linear_combination (90903183/100000000000000 : ℝ)*(lower0) + (780901/1250000000000 : ℝ)*(upper3) + (1531859/6250000000000 : ℝ)*(upper4) + (91543/10000000000000 : ℝ)*(lower5) + (1501576565064571/50000000000000 : ℝ)*(major0) + (1501576565064571/50000000000000 : ℝ)*(major1) + (1501576565064571/50000000000000 : ℝ)*(major2) + (253228118663621/6250000000000 : ℝ)*(sp0) + (4051616905251507/100000000000000 : ℝ)*(sp1) + (810327789102037/20000000000000 : ℝ)*(sp2) + (386999270368787/20000000000000 : ℝ)*(sp3) + (32993366429/100000000000000 : ℝ)*(sp5) + (43812431/400000000000 : ℝ)*(sp6) + (4335764151/100000000000000 : ℝ)*(sp11) + (967500343804043/50000000000000 : ℝ)*(f.failure) + (253228118663621/6250000000000 : ℝ)*(f.sum) + (1219902165473/353600000000000000000000000 : ℝ)*base66 + (1543346428766299/141440000000000000000000000000 : ℝ)*base68 + (2674211629316059/141440000000000000000000000000 : ℝ)*base70 + (2596603963966299/141440000000000000000000000000 : ℝ)*base72 + (23371898102091/1768000000000000000000000000 : ℝ)*base73 + (2463157621659099/141440000000000000000000000000 : ℝ)*base76 + (1197575316072539/141440000000000000000000000000 : ℝ)*base78 + (7100343139735899/141440000000000000000000000000 : ℝ)*base80 + (1164808368273/353600000000000000000000000 : ℝ)*base82 + (1/100000000000000 : ℝ)*base88 + (56899251/5000000000000000000000 : ℝ)*base89 + (56899251/5000000000000000000000 : ℝ)*base91 + (56899251/5000000000000000000000 : ℝ)*base93 + hcertificate_margin
  ·
    have hcertificate_margin : (10003/12500 : ℝ) ≤ (56594954882144313684623334273/70720000000000000000000000000 : ℝ) := by norm_num
    linear_combination (243482647/100000000000000 : ℝ)*(lower3) + (12164799/10000000000000 : ℝ)*(upper4) + (194698327/50000000000000 : ℝ)*(lower5) + (1657408868627219/50000000000000 : ℝ)*(major0) + (1657408868627219/50000000000000 : ℝ)*(major1) + (1657408868627219/50000000000000 : ℝ)*(major2) + (23099098291/50000000000000 : ℝ)*(sp0) + (696182936723/100000000000000 : ℝ)*(sp1) + (12021299733/1562500000000 : ℝ)*(sp2) + (18400731089/5000000000000 : ℝ)*(sp3) + (2233550153802721/50000000000000 : ℝ)*(sp8) + (4466450322865301/100000000000000 : ℝ)*(sp9) + (558297142827389/12500000000000 : ℝ)*(sp10) + (2135445353179079/100000000000000 : ℝ)*(sp11) + (106790668390043/5000000000000 : ℝ)*(f.failure) + (558393313225253/12500000000000 : ℝ)*(f.sum) + (3630979846427/1768000000000000000000000000 : ℝ)*base65 + (312927622151309/141440000000000000000000000000 : ℝ)*base67 + (339101340547571/141440000000000000000000000000 : ℝ)*base70 + (181749597536269/141440000000000000000000000000 : ℝ)*base71 + (1503803278617/353600000000000000000000000 : ℝ)*base74 + (422464627911309/141440000000000000000000000000 : ℝ)*base75 + (102413187734771/141440000000000000000000000000 : ℝ)*base78 + (34646169218189/141440000000000000000000000000 : ℝ)*base79 + (2166193216293/1768000000000000000000000000 : ℝ)*base82 + (5901251/500000000000000000000 : ℝ)*base89 + (5901251/500000000000000000000 : ℝ)*base91 + (5901251/500000000000000000000 : ℝ)*base93 + (1/100000000000000 : ℝ)*base96 + hcertificate_margin
  ·
    have hcertificate_margin : (-84399/100000 : ℝ) ≤ (-573894393499110851253673167/680000000000000000000000000 : ℝ) := by norm_num
    linear_combination (58191363/50000000000000 : ℝ)*(lower0) + (22599731/25000000000000 : ℝ)*(lower1) + (161043/1000000000000 : ℝ)*(lower3) + (1406703/25000000000000 : ℝ)*(lower4) + (209460163018171/6250000000000 : ℝ)*(major0) + (209460163018171/6250000000000 : ℝ)*(major1) + (209460163018171/6250000000000 : ℝ)*(major2) + (67981505669/50000000000000 : ℝ)*(sp5) + (29859680817/50000000000000 : ℝ)*(sp6) + (1245345553/100000000000000 : ℝ)*(sp7) + (91429944506069/2000000000000 : ℝ)*(sp12) + (4571361262292113/100000000000000 : ℝ)*(sp13) + (4571437505941817/100000000000000 : ℝ)*(sp14) + (53983970601129/2500000000000 : ℝ)*(sp15) + (2159360069390713/100000000000000 : ℝ)*(f.failure) + (91429944506069/2000000000000 : ℝ)*(f.sum) + (26578962503/17000000000000000000000000 : ℝ)*base66 + (14963300379943/1360000000000000000000000000 : ℝ)*base68 + (4540450430423/1360000000000000000000000000 : ℝ)*base70 + (19688259626343/1360000000000000000000000000 : ℝ)*base72 + (28383913193/17000000000000000000000000 : ℝ)*base74 + (11443097854343/1360000000000000000000000000 : ℝ)*base76 + (13792676569223/1360000000000000000000000000 : ℝ)*base78 + (28605277934583/1360000000000000000000000000 : ℝ)*base80 + (82299085139/8500000000000000000000000 : ℝ)*base81 + (1/100000000000000 : ℝ)*base85 + (1/100000000000000 : ℝ)*base87 + (38011441/10000000000000000000000 : ℝ)*base89 + (38011441/10000000000000000000000 : ℝ)*base91 + (38011441/10000000000000000000000 : ℝ)*base93 + hcertificate_margin
theorem rectangle_w1354_box (p A d : ℝ) (hA : A ≤ 3) (hpa : (4313/1024 : ℝ) ≤ p) (hpb : p ≤ (2157/512 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (155201657/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (7357/50000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (5589/50000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(3143/5000 : ℝ) ≤ X j i ∧ X j i ≤ -(11793/20000 : ℝ) else (10003/12500 : ℝ) ≤ X j i ∧ X j i ≤ (84399/100000 : ℝ) := by
  exact frame_box_of_interval_base (base_rectangle_w1354_box p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
theorem rectangle_block_w1354_b2 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4313/1024 : ℝ) ≤ p) (hpb : p ≤ (2157/512 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (155201657/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (7361/50000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (1117/10000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(3143/5000 : ℝ) ≤ X j i ∧ X j i ≤ -(11793/20000 : ℝ) else (10003/12500 : ℝ) ≤ X j i ∧ X j i ≤ (84399/100000 : ℝ) := by
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have h0 := rectangle_w1354_s6 p A d hA hpa hpb X hX hsign hratio hlower
  have h1 := rectangle_w1354_s7 p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h0 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h0 i h hih).1; nlinarith only [hh,hmain i])
  have h2 := rectangle_w1354_box p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h1 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h1 i h hih).1; nlinarith only [hh,hmain i])
  exact h2
end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem solution (p A d : ℝ) (hA : A ≤ 3) (hpa : (4313/1024 : ℝ) ≤ p) (hpb : p ≤ (2157/512 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (155201657/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (7361/50000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (1117/10000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(3143/5000 : ℝ) ≤ X j i ∧ X j i ≤ -(11793/20000 : ℝ) else (10003/12500 : ℝ) ≤ X j i ∧ X j i ≤ (84399/100000 : ℝ) := by
  exact HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1354_b2 p A d hA hpa hpb X hX hsign hratio hlower

#print axioms solution
