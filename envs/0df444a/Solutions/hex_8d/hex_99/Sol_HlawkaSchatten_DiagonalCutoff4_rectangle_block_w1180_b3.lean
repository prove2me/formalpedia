-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1180_b3
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T15:49:21.15122+00:00
-- url     : https://prove2.me/submissions/4148e76a-bd85-46a7-b990-d5a9e0da4a24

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
theorem support_rectangle_w1180_box_0 (p : ℝ) (hpa : (2093/512 : ℝ) ≤ p) (hpb : p ≤ (8373/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (-505798933/2500000000 : ℝ)*x 0 + (1343940257/2500000000 : ℝ)*x 1 + (2687880527/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (505798933/2500000000 : ℝ)^8373 ≤ (12059708553757/100000000000000 : ℝ)^6325 := by
    have hnat : (505798933 : ℕ)^8373*100000000000000^6325 ≤ 12059708553757^6325*2500000000^8373 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      505798933 2500000000 12059708553757 100000000000000 8373 6325 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1343940257/2500000000 : ℝ)^8373 ≤ (43970145570357/100000000000000 : ℝ)^6325 := by
    have hnat : (1343940257 : ℕ)^8373*100000000000000^6325 ≤ 43970145570357^6325*2500000000^8373 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1343940257 2500000000 43970145570357 100000000000000 8373 6325 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2687880527/5000000000 : ℝ)^8373 ≤ (43970145851879/100000000000000 : ℝ)^6325 := by
    have hnat : (2687880527 : ℕ)^8373*100000000000000^6325 ≤ 43970145851879^6325*5000000000^8373 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2687880527 5000000000 43970145851879 100000000000000 8373 6325 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8373/2048 : ℝ)) 8373 6325 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-505798933/2500000000 : ℝ), (1343940257/2500000000 : ℝ), (2687880527/5000000000 : ℝ)] ![(12059708553757/100000000000000 : ℝ), (43970145570357/100000000000000 : ℝ), (43970145851879/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-505798933/2500000000 : ℝ)|^8373 ≤ (12059708553757/100000000000000 : ℝ)^6325
        have hw : |(-505798933/2500000000 : ℝ)|=(505798933/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1343940257/2500000000 : ℝ)|^8373 ≤ (43970145570357/100000000000000 : ℝ)^6325
        have hw : |(1343940257/2500000000 : ℝ)|=(1343940257/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2687880527/5000000000 : ℝ)|^8373 ≤ (43970145851879/100000000000000 : ℝ)^6325
        have hw : |(2687880527/5000000000 : ℝ)|=(2687880527/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1180_box_1 (p : ℝ) (hpa : (2093/512 : ℝ) ≤ p) (hpb : p ≤ (8373/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (1059264327/2000000000 : ℝ)*x 0 + (-532755517/2500000000 : ℝ)*x 1 + (5375760847/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1059264327/2000000000 : ℝ)^8373 ≤ (43112059836251/100000000000000 : ℝ)^6325 := by
    have hnat : (1059264327 : ℕ)^8373*100000000000000^6325 ≤ 43112059836251^6325*2000000000^8373 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1059264327 2000000000 43112059836251 100000000000000 8373 6325 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (532755517/2500000000 : ℝ)^8373 ≤ (6458898266277/50000000000000 : ℝ)^6325 := by
    have hnat : (532755517 : ℕ)^8373*50000000000000^6325 ≤ 6458898266277^6325*2500000000^8373 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      532755517 2500000000 6458898266277 50000000000000 8373 6325 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5375760847/10000000000 : ℝ)^8373 ≤ (43970143610533/100000000000000 : ℝ)^6325 := by
    have hnat : (5375760847 : ℕ)^8373*100000000000000^6325 ≤ 43970143610533^6325*10000000000^8373 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5375760847 10000000000 43970143610533 100000000000000 8373 6325 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8373/2048 : ℝ)) 8373 6325 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1059264327/2000000000 : ℝ), (-532755517/2500000000 : ℝ), (5375760847/10000000000 : ℝ)] ![(43112059836251/100000000000000 : ℝ), (6458898266277/50000000000000 : ℝ), (43970143610533/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1059264327/2000000000 : ℝ)|^8373 ≤ (43112059836251/100000000000000 : ℝ)^6325
        have hw : |(1059264327/2000000000 : ℝ)|=(1059264327/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-532755517/2500000000 : ℝ)|^8373 ≤ (6458898266277/50000000000000 : ℝ)^6325
        have hw : |(-532755517/2500000000 : ℝ)|=(532755517/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5375760847/10000000000 : ℝ)|^8373 ≤ (43970143610533/100000000000000 : ℝ)^6325
        have hw : |(5375760847/10000000000 : ℝ)|=(5375760847/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1180_box_2 (p : ℝ) (hpa : (2093/512 : ℝ) ≤ p) (hpb : p ≤ (8373/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (529632207/1000000000 : ℝ)*x 0 + (671970063/1250000000 : ℝ)*x 1 + (-532755487/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (529632207/1000000000 : ℝ)^8373 ≤ (1724482580947/4000000000000 : ℝ)^6325 := by
    have hnat : (529632207 : ℕ)^8373*4000000000000^6325 ≤ 1724482580947^6325*1000000000^8373 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      529632207 1000000000 1724482580947 4000000000000 8373 6325 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (671970063/1250000000 : ℝ)^8373 ≤ (10992534974153/25000000000000 : ℝ)^6325 := by
    have hnat : (671970063 : ℕ)^8373*25000000000000^6325 ≤ 10992534974153^6325*1250000000^8373 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      671970063 1250000000 10992534974153 25000000000000 8373 6325 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (532755487/2500000000 : ℝ)^8373 ≤ (12917795569607/100000000000000 : ℝ)^6325 := by
    have hnat : (532755487 : ℕ)^8373*100000000000000^6325 ≤ 12917795569607^6325*2500000000^8373 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      532755487 2500000000 12917795569607 100000000000000 8373 6325 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8373/2048 : ℝ)) 8373 6325 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(529632207/1000000000 : ℝ), (671970063/1250000000 : ℝ), (-532755487/2500000000 : ℝ)] ![(1724482580947/4000000000000 : ℝ), (10992534974153/25000000000000 : ℝ), (12917795569607/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(529632207/1000000000 : ℝ)|^8373 ≤ (1724482580947/4000000000000 : ℝ)^6325
        have hw : |(529632207/1000000000 : ℝ)|=(529632207/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(671970063/1250000000 : ℝ)|^8373 ≤ (10992534974153/25000000000000 : ℝ)^6325
        have hw : |(671970063/1250000000 : ℝ)|=(671970063/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-532755487/2500000000 : ℝ)|^8373 ≤ (12917795569607/100000000000000 : ℝ)^6325
        have hw : |(-532755487/2500000000 : ℝ)|=(532755487/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1180_box_3 (p : ℝ) (hpa : (2093/512 : ℝ) ≤ p) (hpb : p ≤ (8373/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (2233246479/5000000000 : ℝ)*x 0 + (4307859887/10000000000 : ℝ)*x 1 + (269241227/625000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2233246479/5000000000 : ℝ)^8373 ≤ (688109872209/2000000000000 : ℝ)^6325 := by
    have hnat : (2233246479 : ℕ)^8373*2000000000000^6325 ≤ 688109872209^6325*5000000000^8373 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2233246479 5000000000 688109872209 2000000000000 8373 6325 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4307859887/10000000000 : ℝ)^8373 ≤ (3279725446889/10000000000000 : ℝ)^6325 := by
    have hnat : (4307859887 : ℕ)^8373*10000000000000^6325 ≤ 3279725446889^6325*10000000000^8373 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4307859887 10000000000 3279725446889 10000000000000 8373 6325 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (269241227/625000000 : ℝ)^8373 ≤ (32797251898869/100000000000000 : ℝ)^6325 := by
    have hnat : (269241227 : ℕ)^8373*100000000000000^6325 ≤ 32797251898869^6325*625000000^8373 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      269241227 625000000 32797251898869 100000000000000 8373 6325 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8373/2048 : ℝ)) 8373 6325 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2233246479/5000000000 : ℝ), (4307859887/10000000000 : ℝ), (269241227/625000000 : ℝ)] ![(688109872209/2000000000000 : ℝ), (3279725446889/10000000000000 : ℝ), (32797251898869/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2233246479/5000000000 : ℝ)|^8373 ≤ (688109872209/2000000000000 : ℝ)^6325
        have hw : |(2233246479/5000000000 : ℝ)|=(2233246479/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4307859887/10000000000 : ℝ)|^8373 ≤ (3279725446889/10000000000000 : ℝ)^6325
        have hw : |(4307859887/10000000000 : ℝ)|=(4307859887/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(269241227/625000000 : ℝ)|^8373 ≤ (32797251898869/100000000000000 : ℝ)^6325
        have hw : |(269241227/625000000 : ℝ)|=(269241227/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1180_box_4 (p : ℝ) (hpa : (2093/512 : ℝ) ≤ p) (hpb : p ≤ (8373/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (-2275882481/10000000000 : ℝ)*x 0 + (5281607881/10000000000 : ℝ)*x 1 + (330100491/625000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2275882481/10000000000 : ℝ)^8373 ≤ (1409283950089/10000000000000 : ℝ)^6325 := by
    have hnat : (2275882481 : ℕ)^8373*10000000000000^6325 ≤ 1409283950089^6325*10000000000^8373 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2275882481 10000000000 1409283950089 10000000000000 8373 6325 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5281607881/10000000000 : ℝ)^8373 ≤ (4295358037863/10000000000000 : ℝ)^6325 := by
    have hnat : (5281607881 : ℕ)^8373*10000000000000^6325 ≤ 4295358037863^6325*10000000000^8373 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5281607881 10000000000 4295358037863 10000000000000 8373 6325 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (330100491/625000000 : ℝ)^8373 ≤ (1073839502737/2500000000000 : ℝ)^6325 := by
    have hnat : (330100491 : ℕ)^8373*2500000000000^6325 ≤ 1073839502737^6325*625000000^8373 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      330100491 625000000 1073839502737 2500000000000 8373 6325 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8373/2048 : ℝ)) 8373 6325 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-2275882481/10000000000 : ℝ), (5281607881/10000000000 : ℝ), (330100491/625000000 : ℝ)] ![(1409283950089/10000000000000 : ℝ), (4295358037863/10000000000000 : ℝ), (1073839502737/2500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-2275882481/10000000000 : ℝ)|^8373 ≤ (1409283950089/10000000000000 : ℝ)^6325
        have hw : |(-2275882481/10000000000 : ℝ)|=(2275882481/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5281607881/10000000000 : ℝ)|^8373 ≤ (4295358037863/10000000000000 : ℝ)^6325
        have hw : |(5281607881/10000000000 : ℝ)|=(5281607881/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(330100491/625000000 : ℝ)|^8373 ≤ (1073839502737/2500000000000 : ℝ)^6325
        have hw : |(330100491/625000000 : ℝ)|=(330100491/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1180_box_5 (p : ℝ) (hpa : (2093/512 : ℝ) ≤ p) (hpb : p ≤ (8373/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (26813921/50000000 : ℝ)*x 0 + (-1084084939/5000000000 : ℝ)*x 1 + (5281607863/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (26813921/50000000 : ℝ)^8373 ≤ (21914845284961/50000000000000 : ℝ)^6325 := by
    have hnat : (26813921 : ℕ)^8373*50000000000000^6325 ≤ 21914845284961^6325*50000000^8373 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      26813921 50000000 21914845284961 50000000000000 8373 6325 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1084084939/5000000000 : ℝ)^8373 ≤ (165209115477/1250000000000 : ℝ)^6325 := by
    have hnat : (1084084939 : ℕ)^8373*1250000000000^6325 ≤ 165209115477^6325*5000000000^8373 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1084084939 5000000000 165209115477 1250000000000 8373 6325 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5281607863/10000000000 : ℝ)^8373 ≤ (21476790092421/50000000000000 : ℝ)^6325 := by
    have hnat : (5281607863 : ℕ)^8373*50000000000000^6325 ≤ 21476790092421^6325*10000000000^8373 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5281607863 10000000000 21476790092421 50000000000000 8373 6325 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8373/2048 : ℝ)) 8373 6325 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(26813921/50000000 : ℝ), (-1084084939/5000000000 : ℝ), (5281607863/10000000000 : ℝ)] ![(21914845284961/50000000000000 : ℝ), (165209115477/1250000000000 : ℝ), (21476790092421/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(26813921/50000000 : ℝ)|^8373 ≤ (21914845284961/50000000000000 : ℝ)^6325
        have hw : |(26813921/50000000 : ℝ)|=(26813921/50000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1084084939/5000000000 : ℝ)|^8373 ≤ (165209115477/1250000000000 : ℝ)^6325
        have hw : |(-1084084939/5000000000 : ℝ)|=(1084084939/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5281607863/10000000000 : ℝ)|^8373 ≤ (21476790092421/50000000000000 : ℝ)^6325
        have hw : |(5281607863/10000000000 : ℝ)|=(5281607863/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1180_box_6 (p : ℝ) (hpa : (2093/512 : ℝ) ≤ p) (hpb : p ≤ (8373/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (5362784287/10000000000 : ℝ)*x 0 + (2640803933/5000000000 : ℝ)*x 1 + (-542042439/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5362784287/10000000000 : ℝ)^8373 ≤ (54787114389/125000000000 : ℝ)^6325 := by
    have hnat : (5362784287 : ℕ)^8373*125000000000^6325 ≤ 54787114389^6325*10000000000^8373 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5362784287 10000000000 54787114389 125000000000 8373 6325 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2640803933/5000000000 : ℝ)^8373 ≤ (2147679010857/5000000000000 : ℝ)^6325 := by
    have hnat : (2640803933 : ℕ)^8373*5000000000000^6325 ≤ 2147679010857^6325*5000000000^8373 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2640803933 5000000000 2147679010857 5000000000000 8373 6325 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (542042439/2500000000 : ℝ)^8373 ≤ (1321672825367/10000000000000 : ℝ)^6325 := by
    have hnat : (542042439 : ℕ)^8373*10000000000000^6325 ≤ 1321672825367^6325*2500000000^8373 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      542042439 2500000000 1321672825367 10000000000000 8373 6325 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8373/2048 : ℝ)) 8373 6325 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5362784287/10000000000 : ℝ), (2640803933/5000000000 : ℝ), (-542042439/2500000000 : ℝ)] ![(54787114389/125000000000 : ℝ), (2147679010857/5000000000000 : ℝ), (1321672825367/10000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5362784287/10000000000 : ℝ)|^8373 ≤ (54787114389/125000000000 : ℝ)^6325
        have hw : |(5362784287/10000000000 : ℝ)|=(5362784287/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2640803933/5000000000 : ℝ)|^8373 ≤ (2147679010857/5000000000000 : ℝ)^6325
        have hw : |(2640803933/5000000000 : ℝ)|=(2640803933/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-542042439/2500000000 : ℝ)|^8373 ≤ (1321672825367/10000000000000 : ℝ)^6325
        have hw : |(-542042439/2500000000 : ℝ)|=(542042439/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1180_box_7 (p : ℝ) (hpa : (2093/512 : ℝ) ≤ p) (hpb : p ≤ (8373/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (4251828551/10000000000 : ℝ)*x 0 + (4415171367/10000000000 : ℝ)*x 1 + (4415171461/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4251828551/10000000000 : ℝ)^8373 ≤ (8058433636923/25000000000000 : ℝ)^6325 := by
    have hnat : (4251828551 : ℕ)^8373*25000000000000^6325 ≤ 8058433636923^6325*10000000000^8373 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4251828551 10000000000 8058433636923 25000000000000 8373 6325 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4415171367/10000000000 : ℝ)^8373 ≤ (8470783059597/25000000000000 : ℝ)^6325 := by
    have hnat : (4415171367 : ℕ)^8373*25000000000000^6325 ≤ 8470783059597^6325*10000000000^8373 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4415171367 10000000000 8470783059597 25000000000000 8373 6325 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4415171461/10000000000 : ℝ)^8373 ≤ (16941566596673/50000000000000 : ℝ)^6325 := by
    have hnat : (4415171461 : ℕ)^8373*50000000000000^6325 ≤ 16941566596673^6325*10000000000^8373 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4415171461 10000000000 16941566596673 50000000000000 8373 6325 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8373/2048 : ℝ)) 8373 6325 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4251828551/10000000000 : ℝ), (4415171367/10000000000 : ℝ), (4415171461/10000000000 : ℝ)] ![(8058433636923/25000000000000 : ℝ), (8470783059597/25000000000000 : ℝ), (16941566596673/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4251828551/10000000000 : ℝ)|^8373 ≤ (8058433636923/25000000000000 : ℝ)^6325
        have hw : |(4251828551/10000000000 : ℝ)|=(4251828551/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4415171367/10000000000 : ℝ)|^8373 ≤ (8470783059597/25000000000000 : ℝ)^6325
        have hw : |(4415171367/10000000000 : ℝ)|=(4415171367/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4415171461/10000000000 : ℝ)|^8373 ≤ (16941566596673/50000000000000 : ℝ)^6325
        have hw : |(4415171461/10000000000 : ℝ)|=(4415171461/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1180_box_8 (p : ℝ) (hpa : (2093/512 : ℝ) ≤ p) (hpb : p ≤ (8373/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (-1111499613/5000000000 : ℝ)*x 0 + (5217501957/10000000000 : ℝ)*x 1 + (336585759/625000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1111499613/5000000000 : ℝ)^8373 ≤ (3415245147861/25000000000000 : ℝ)^6325 := by
    have hnat : (1111499613 : ℕ)^8373*25000000000000^6325 ≤ 3415245147861^6325*5000000000^8373 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1111499613 5000000000 3415245147861 25000000000000 8373 6325 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5217501957/10000000000 : ℝ)^8373 ≤ (42264776880983/100000000000000 : ℝ)^6325 := by
    have hnat : (5217501957 : ℕ)^8373*100000000000000^6325 ≤ 42264776880983^6325*10000000000^8373 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5217501957 10000000000 42264776880983 100000000000000 8373 6325 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (336585759/625000000 : ℝ)^8373 ≤ (4407424251121/10000000000000 : ℝ)^6325 := by
    have hnat : (336585759 : ℕ)^8373*10000000000000^6325 ≤ 4407424251121^6325*625000000^8373 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      336585759 625000000 4407424251121 10000000000000 8373 6325 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8373/2048 : ℝ)) 8373 6325 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1111499613/5000000000 : ℝ), (5217501957/10000000000 : ℝ), (336585759/625000000 : ℝ)] ![(3415245147861/25000000000000 : ℝ), (42264776880983/100000000000000 : ℝ), (4407424251121/10000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1111499613/5000000000 : ℝ)|^8373 ≤ (3415245147861/25000000000000 : ℝ)^6325
        have hw : |(-1111499613/5000000000 : ℝ)|=(1111499613/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5217501957/10000000000 : ℝ)|^8373 ≤ (42264776880983/100000000000000 : ℝ)^6325
        have hw : |(5217501957/10000000000 : ℝ)|=(5217501957/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(336585759/625000000 : ℝ)|^8373 ≤ (4407424251121/10000000000000 : ℝ)^6325
        have hw : |(336585759/625000000 : ℝ)|=(336585759/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1180_box_9 (p : ℝ) (hpa : (2093/512 : ℝ) ≤ p) (hpb : p ≤ (8373/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (5289534467/10000000000 : ℝ)*x 0 + (-531790293/2500000000 : ℝ)*x 1 + (5385371703/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5289534467/10000000000 : ℝ)^8373 ≤ (672483415837/1562500000000 : ℝ)^6325 := by
    have hnat : (5289534467 : ℕ)^8373*1562500000000^6325 ≤ 672483415837^6325*10000000000^8373 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5289534467 10000000000 672483415837 1562500000000 8373 6325 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (531790293/2500000000 : ℝ)^8373 ≤ (6443411822357/50000000000000 : ℝ)^6325 := by
    have hnat : (531790293 : ℕ)^8373*50000000000000^6325 ≤ 6443411822357^6325*2500000000^8373 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      531790293 2500000000 6443411822357 50000000000000 8373 6325 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5385371703/10000000000 : ℝ)^8373 ≤ (22037118866703/50000000000000 : ℝ)^6325 := by
    have hnat : (5385371703 : ℕ)^8373*50000000000000^6325 ≤ 22037118866703^6325*10000000000^8373 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5385371703 10000000000 22037118866703 50000000000000 8373 6325 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8373/2048 : ℝ)) 8373 6325 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5289534467/10000000000 : ℝ), (-531790293/2500000000 : ℝ), (5385371703/10000000000 : ℝ)] ![(672483415837/1562500000000 : ℝ), (6443411822357/50000000000000 : ℝ), (22037118866703/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5289534467/10000000000 : ℝ)|^8373 ≤ (672483415837/1562500000000 : ℝ)^6325
        have hw : |(5289534467/10000000000 : ℝ)|=(5289534467/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-531790293/2500000000 : ℝ)|^8373 ≤ (6443411822357/50000000000000 : ℝ)^6325
        have hw : |(-531790293/2500000000 : ℝ)|=(531790293/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5385371703/10000000000 : ℝ)|^8373 ≤ (22037118866703/50000000000000 : ℝ)^6325
        have hw : |(5385371703/10000000000 : ℝ)|=(5385371703/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1180_box_10 (p : ℝ) (hpa : (2093/512 : ℝ) ≤ p) (hpb : p ≤ (8373/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (5289534343/10000000000 : ℝ)*x 0 + (2692685617/5000000000 : ℝ)*x 1 + (-2127161971/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5289534343/10000000000 : ℝ)^8373 ≤ (21519468638969/50000000000000 : ℝ)^6325 := by
    have hnat : (5289534343 : ℕ)^8373*50000000000000^6325 ≤ 21519468638969^6325*10000000000^8373 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5289534343 10000000000 21519468638969 50000000000000 8373 6325 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2692685617/5000000000 : ℝ)^8373 ≤ (176296930609/400000000000 : ℝ)^6325 := by
    have hnat : (2692685617 : ℕ)^8373*400000000000^6325 ≤ 176296930609^6325*5000000000^8373 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2692685617 5000000000 176296930609 400000000000 8373 6325 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2127161971/10000000000 : ℝ)^8373 ≤ (12886830052571/100000000000000 : ℝ)^6325 := by
    have hnat : (2127161971 : ℕ)^8373*100000000000000^6325 ≤ 12886830052571^6325*10000000000^8373 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2127161971 10000000000 12886830052571 100000000000000 8373 6325 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8373/2048 : ℝ)) 8373 6325 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5289534343/10000000000 : ℝ), (2692685617/5000000000 : ℝ), (-2127161971/10000000000 : ℝ)] ![(21519468638969/50000000000000 : ℝ), (176296930609/400000000000 : ℝ), (12886830052571/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5289534343/10000000000 : ℝ)|^8373 ≤ (21519468638969/50000000000000 : ℝ)^6325
        have hw : |(5289534343/10000000000 : ℝ)|=(5289534343/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2692685617/5000000000 : ℝ)|^8373 ≤ (176296930609/400000000000 : ℝ)^6325
        have hw : |(2692685617/5000000000 : ℝ)|=(2692685617/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2127161971/10000000000 : ℝ)|^8373 ≤ (12886830052571/100000000000000 : ℝ)^6325
        have hw : |(-2127161971/10000000000 : ℝ)|=(2127161971/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1180_box_11 (p : ℝ) (hpa : (2093/512 : ℝ) ≤ p) (hpb : p ≤ (8373/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (448813273/1000000000 : ℝ)*x 0 + (4296899363/10000000000 : ℝ)*x 1 + (2148449661/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (448813273/1000000000 : ℝ)^8373 ≤ (34626331977917/100000000000000 : ℝ)^6325 := by
    have hnat : (448813273 : ℕ)^8373*100000000000000^6325 ≤ 34626331977917^6325*1000000000^8373 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      448813273 1000000000 34626331977917 100000000000000 8373 6325 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4296899363/10000000000 : ℝ)^8373 ≤ (16343417104357/50000000000000 : ℝ)^6325 := by
    have hnat : (4296899363 : ℕ)^8373*50000000000000^6325 ≤ 16343417104357^6325*10000000000^8373 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4296899363 10000000000 16343417104357 50000000000000 8373 6325 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2148449661/5000000000 : ℝ)^8373 ≤ (8171708448959/25000000000000 : ℝ)^6325 := by
    have hnat : (2148449661 : ℕ)^8373*25000000000000^6325 ≤ 8171708448959^6325*5000000000^8373 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2148449661 5000000000 8171708448959 25000000000000 8373 6325 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8373/2048 : ℝ)) 8373 6325 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(448813273/1000000000 : ℝ), (4296899363/10000000000 : ℝ), (2148449661/5000000000 : ℝ)] ![(34626331977917/100000000000000 : ℝ), (16343417104357/50000000000000 : ℝ), (8171708448959/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(448813273/1000000000 : ℝ)|^8373 ≤ (34626331977917/100000000000000 : ℝ)^6325
        have hw : |(448813273/1000000000 : ℝ)|=(448813273/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4296899363/10000000000 : ℝ)|^8373 ≤ (16343417104357/50000000000000 : ℝ)^6325
        have hw : |(4296899363/10000000000 : ℝ)|=(4296899363/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2148449661/5000000000 : ℝ)|^8373 ≤ (8171708448959/25000000000000 : ℝ)^6325
        have hw : |(2148449661/5000000000 : ℝ)|=(2148449661/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1180_box_12 (p : ℝ) (hpa : (2093/512 : ℝ) ≤ p) (hpb : p ≤ (8373/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (-2076375391/10000000000 : ℝ)*x 0 + (5438615711/10000000000 : ℝ)*x 1 + (5273552893/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2076375391/10000000000 : ℝ)^8373 ≤ (12481112347311/100000000000000 : ℝ)^6325 := by
    have hnat : (2076375391 : ℕ)^8373*100000000000000^6325 ≤ 12481112347311^6325*10000000000^8373 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2076375391 10000000000 12481112347311 100000000000000 8373 6325 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5438615711/10000000000 : ℝ)^8373 ≤ (89304011459/200000000000 : ℝ)^6325 := by
    have hnat : (5438615711 : ℕ)^8373*200000000000^6325 ≤ 89304011459^6325*10000000000^8373 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5438615711 10000000000 89304011459 200000000000 8373 6325 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5273552893/10000000000 : ℝ)^8373 ≤ (42866881916781/100000000000000 : ℝ)^6325 := by
    have hnat : (5273552893 : ℕ)^8373*100000000000000^6325 ≤ 42866881916781^6325*10000000000^8373 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5273552893 10000000000 42866881916781 100000000000000 8373 6325 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8373/2048 : ℝ)) 8373 6325 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-2076375391/10000000000 : ℝ), (5438615711/10000000000 : ℝ), (5273552893/10000000000 : ℝ)] ![(12481112347311/100000000000000 : ℝ), (89304011459/200000000000 : ℝ), (42866881916781/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-2076375391/10000000000 : ℝ)|^8373 ≤ (12481112347311/100000000000000 : ℝ)^6325
        have hw : |(-2076375391/10000000000 : ℝ)|=(2076375391/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5438615711/10000000000 : ℝ)|^8373 ≤ (89304011459/200000000000 : ℝ)^6325
        have hw : |(5438615711/10000000000 : ℝ)|=(5438615711/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5273552893/10000000000 : ℝ)|^8373 ≤ (42866881916781/100000000000000 : ℝ)^6325
        have hw : |(5273552893/10000000000 : ℝ)|=(5273552893/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1180_box_13 (p : ℝ) (hpa : (2093/512 : ℝ) ≤ p) (hpb : p ≤ (8373/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (5368468393/10000000000 : ℝ)*x 0 + (-8685163/40000000 : ℝ)*x 1 + (263677639/500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5368468393/10000000000 : ℝ)^8373 ≤ (43891200036551/100000000000000 : ℝ)^6325 := by
    have hnat : (5368468393 : ℕ)^8373*100000000000000^6325 ≤ 43891200036551^6325*10000000000^8373 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5368468393 10000000000 43891200036551 100000000000000 8373 6325 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (8685163/40000000 : ℝ)^8373 ≤ (3310479812419/25000000000000 : ℝ)^6325 := by
    have hnat : (8685163 : ℕ)^8373*25000000000000^6325 ≤ 3310479812419^6325*40000000^8373 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      8685163 40000000 3310479812419 25000000000000 8373 6325 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (263677639/500000000 : ℝ)^8373 ≤ (1714675228033/4000000000000 : ℝ)^6325 := by
    have hnat : (263677639 : ℕ)^8373*4000000000000^6325 ≤ 1714675228033^6325*500000000^8373 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      263677639 500000000 1714675228033 4000000000000 8373 6325 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8373/2048 : ℝ)) 8373 6325 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5368468393/10000000000 : ℝ), (-8685163/40000000 : ℝ), (263677639/500000000 : ℝ)] ![(43891200036551/100000000000000 : ℝ), (3310479812419/25000000000000 : ℝ), (1714675228033/4000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5368468393/10000000000 : ℝ)|^8373 ≤ (43891200036551/100000000000000 : ℝ)^6325
        have hw : |(5368468393/10000000000 : ℝ)|=(5368468393/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-8685163/40000000 : ℝ)|^8373 ≤ (3310479812419/25000000000000 : ℝ)^6325
        have hw : |(-8685163/40000000 : ℝ)|=(8685163/40000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(263677639/500000000 : ℝ)|^8373 ≤ (1714675228033/4000000000000 : ℝ)^6325
        have hw : |(263677639/500000000 : ℝ)|=(263677639/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1180_box_14 (p : ℝ) (hpa : (2093/512 : ℝ) ≤ p) (hpb : p ≤ (8373/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (5368468537/10000000000 : ℝ)*x 0 + (2636776283/5000000000 : ℝ)*x 1 + (-2171290841/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5368468537/10000000000 : ℝ)^8373 ≤ (43891201595063/100000000000000 : ℝ)^6325 := by
    have hnat : (5368468537 : ℕ)^8373*100000000000000^6325 ≤ 43891201595063^6325*10000000000^8373 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5368468537 10000000000 43891201595063 100000000000000 8373 6325 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2636776283/5000000000 : ℝ)^8373 ≤ (42866878398043/100000000000000 : ℝ)^6325 := by
    have hnat : (2636776283 : ℕ)^8373*100000000000000^6325 ≤ 42866878398043^6325*5000000000^8373 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2636776283 5000000000 42866878398043 100000000000000 8373 6325 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2171290841/10000000000 : ℝ)^8373 ≤ (264838399687/2000000000000 : ℝ)^6325 := by
    have hnat : (2171290841 : ℕ)^8373*2000000000000^6325 ≤ 264838399687^6325*10000000000^8373 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2171290841 10000000000 264838399687 2000000000000 8373 6325 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8373/2048 : ℝ)) 8373 6325 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5368468537/10000000000 : ℝ), (2636776283/5000000000 : ℝ), (-2171290841/10000000000 : ℝ)] ![(43891201595063/100000000000000 : ℝ), (42866878398043/100000000000000 : ℝ), (264838399687/2000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5368468537/10000000000 : ℝ)|^8373 ≤ (43891201595063/100000000000000 : ℝ)^6325
        have hw : |(5368468537/10000000000 : ℝ)|=(5368468537/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2636776283/5000000000 : ℝ)|^8373 ≤ (42866878398043/100000000000000 : ℝ)^6325
        have hw : |(2636776283/5000000000 : ℝ)|=(2636776283/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2171290841/10000000000 : ℝ)|^8373 ≤ (264838399687/2000000000000 : ℝ)^6325
        have hw : |(-2171290841/10000000000 : ℝ)|=(2171290841/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1180_box_15 (p : ℝ) (hpa : (2093/512 : ℝ) ≤ p) (hpb : p ≤ (8373/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (4233232057/10000000000 : ℝ)*x 0 + (1106086847/2500000000 : ℝ)*x 1 + (553043391/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4233232057/10000000000 : ℝ)^8373 ≤ (8011808664427/25000000000000 : ℝ)^6325 := by
    have hnat : (4233232057 : ℕ)^8373*25000000000000^6325 ≤ 8011808664427^6325*10000000000^8373 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4233232057 10000000000 8011808664427 25000000000000 8373 6325 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1106086847/2500000000 : ℝ)^8373 ≤ (16988191993087/50000000000000 : ℝ)^6325 := by
    have hnat : (1106086847 : ℕ)^8373*50000000000000^6325 ≤ 16988191993087^6325*2500000000^8373 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1106086847 2500000000 16988191993087 50000000000000 8373 6325 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (553043391/1250000000 : ℝ)^8373 ≤ (2123523833939/6250000000000 : ℝ)^6325 := by
    have hnat : (553043391 : ℕ)^8373*6250000000000^6325 ≤ 2123523833939^6325*1250000000^8373 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      553043391 1250000000 2123523833939 6250000000000 8373 6325 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8373/2048 : ℝ)) 8373 6325 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4233232057/10000000000 : ℝ), (1106086847/2500000000 : ℝ), (553043391/1250000000 : ℝ)] ![(8011808664427/25000000000000 : ℝ), (16988191993087/50000000000000 : ℝ), (2123523833939/6250000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4233232057/10000000000 : ℝ)|^8373 ≤ (8011808664427/25000000000000 : ℝ)^6325
        have hw : |(4233232057/10000000000 : ℝ)|=(4233232057/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1106086847/2500000000 : ℝ)|^8373 ≤ (16988191993087/50000000000000 : ℝ)^6325
        have hw : |(1106086847/2500000000 : ℝ)|=(1106086847/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(553043391/1250000000 : ℝ)|^8373 ≤ (2123523833939/6250000000000 : ℝ)^6325
        have hw : |(553043391/1250000000 : ℝ)|=(553043391/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1180_box (p A d : ℝ) (hA : A ≤ 3) (hpa : (2093/512 : ℝ) ≤ p) (hpb : p ≤ (8373/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (150215673/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (1407/10000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11403/100000 : ℝ)*pair X i i ≤ pair X i h) :
    -(15559/25000 : ℝ) ≤ X 0 0 ∧ X 0 0 ≤ -(1854/3125 : ℝ) ∧ (19981/25000 : ℝ) ≤ X 0 1 ∧ X 0 1 ≤ (83209/100000 : ℝ) := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (1407/10000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (11403/100000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (1407/10000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (11403/100000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (1407/10000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (11403/100000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (1407/10000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (11403/100000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (1407/10000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (11403/100000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (1407/10000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (11403/100000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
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
  have hpowlo : (11403/100000 : ℝ) ^ (2093/512 : ℝ) ≤ (13970029357365339/100000000000000000000 : ℝ) := by
    have hpowers : (11403/100000 : ℝ)^2093 ≤ (13970029357365339/100000000000000000000 : ℝ)^512 := by
      have hnat : (11403 : ℕ)^2093*100000000000000000000^512 ≤ 13970029357365339^512*100000^2093 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        11403 100000 13970029357365339 100000000000000000000 2093 512 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (11403/100000 : ℝ)) (X := (13970029357365339/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 2093 512 (by norm_num) hpowers
    exact h
  have hpowhi : (1407/10000 : ℝ) ^ (2093/512 : ℝ) ≤ (32985223085621987/100000000000000000000 : ℝ) := by
    have hpowers : (1407/10000 : ℝ)^2093 ≤ (32985223085621987/100000000000000000000 : ℝ)^512 := by
      have hnat : (1407 : ℕ)^2093*100000000000000000000^512 ≤ 32985223085621987^512*10000^2093 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        1407 10000 32985223085621987 100000000000000000000 2093 512 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (1407/10000 : ℝ)) (X := (32985223085621987/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 2093 512 (by norm_num) hpowers
    exact h
  have hcorner00 : (50013970029357365339/50000000000000000000 : ℝ) ≤ (1000068341140587/1000000000000000 : ℝ) ^ (2093/512 : ℝ) := by
    have hpowers : (50013970029357365339/50000000000000000000 : ℝ)^512 ≤ (1000068341140587/1000000000000000 : ℝ)^2093 := by
      have hnat : (50013970029357365339 : ℕ)^512*1000000000000000^2093 ≤ 1000068341140587^2093*50000000000000000000^512 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50013970029357365339 50000000000000000000 1000068341140587 1000000000000000 512 2093 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (1000068341140587/1000000000000000 : ℝ)) (X := (50013970029357365339/50000000000000000000 : ℝ)) (by norm_num) 2093 512 (by norm_num) hpowers
    exact h
  have hcorner10 : (50023477626221493663/50000000000000000000 : ℝ) ≤ (10001148438933383/10000000000000000 : ℝ) ^ (2093/512 : ℝ) := by
    have hpowers : (50023477626221493663/50000000000000000000 : ℝ)^512 ≤ (10001148438933383/10000000000000000 : ℝ)^2093 := by
      have hnat : (50023477626221493663 : ℕ)^512*10000000000000000^2093 ≤ 10001148438933383^2093*50000000000000000000^512 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50023477626221493663 50000000000000000000 10001148438933383 10000000000000000 512 2093 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10001148438933383/10000000000000000 : ℝ)) (X := (50023477626221493663/50000000000000000000 : ℝ)) (by norm_num) 2093 512 (by norm_num) hpowers
    exact h
  have hcorner11 : (50032985223085621987/50000000000000000000 : ℝ) ≤ (312550420826903/312500000000000 : ℝ) ^ (2093/512 : ℝ) := by
    have hpowers : (50032985223085621987/50000000000000000000 : ℝ)^512 ≤ (312550420826903/312500000000000 : ℝ)^2093 := by
      have hnat : (50032985223085621987 : ℕ)^512*312500000000000^2093 ≤ 312550420826903^2093*50000000000000000000^512 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50032985223085621987 50000000000000000000 312550420826903 312500000000000 512 2093 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (312550420826903/312500000000000 : ℝ)) (X := (50032985223085621987/50000000000000000000 : ℝ)) (by norm_num) 2093 512 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(13970029357365339/100000000000000000000 : ℝ) ≤ ((317395443338416593/317500000000000000 : ℝ)+2*(465027527513/266700000000000 : ℝ)*(11403/100000 : ℝ))^(2093/512 : ℝ) := by
    rw [show (317395443338416593/317500000000000000 : ℝ)+2*(465027527513/266700000000000 : ℝ)*(11403/100000 : ℝ)=(1000068341140587/1000000000000000 : ℝ) by norm_num, show 1+2*(13970029357365339/100000000000000000000 : ℝ)=(50013970029357365339/50000000000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(32985223085621987/100000000000000000000 : ℝ)+(13970029357365339/100000000000000000000 : ℝ) ≤ ((317395443338416593/317500000000000000 : ℝ)+(465027527513/266700000000000 : ℝ)*((1407/10000 : ℝ)+(11403/100000 : ℝ)))^(2093/512 : ℝ) := by
    rw [show (317395443338416593/317500000000000000 : ℝ)+(465027527513/266700000000000 : ℝ)*((1407/10000 : ℝ)+(11403/100000 : ℝ))=(10001148438933383/10000000000000000 : ℝ) by norm_num, show 1+(32985223085621987/100000000000000000000 : ℝ)+(13970029357365339/100000000000000000000 : ℝ)=(50023477626221493663/50000000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(32985223085621987/100000000000000000000 : ℝ) ≤ ((317395443338416593/317500000000000000 : ℝ)+2*(465027527513/266700000000000 : ℝ)*(1407/10000 : ℝ))^(2093/512 : ℝ) := by
    rw [show (317395443338416593/317500000000000000 : ℝ)+2*(465027527513/266700000000000 : ℝ)*(1407/10000 : ℝ)=(312550420826903/312500000000000 : ℝ) by norm_num, show 1+2*(32985223085621987/100000000000000000000 : ℝ)=(50032985223085621987/50000000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (317395443338416593/317500000000000000 : ℝ)*(X 1 0+X 2 0)+(465027527513/266700000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (2093/512 : ℝ)) (lo := (11403/100000 : ℝ)) (hi := (1407/10000 : ℝ)) (c := (317395443338416593/317500000000000000 : ℝ)) (alpha := (465027527513/266700000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (317395443338416593/317500000000000000 : ℝ)*(X 0 1+X 2 1)+(465027527513/266700000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (2093/512 : ℝ)) (lo := (11403/100000 : ℝ)) (hi := (1407/10000 : ℝ)) (c := (317395443338416593/317500000000000000 : ℝ)) (alpha := (465027527513/266700000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (317395443338416593/317500000000000000 : ℝ)*(X 0 2+X 1 2)+(465027527513/266700000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (2093/512 : ℝ)) (lo := (11403/100000 : ℝ)) (hi := (1407/10000 : ℝ)) (c := (317395443338416593/317500000000000000 : ℝ)) (alpha := (465027527513/266700000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-505798933/2500000000 : ℝ)*X 0 0+(1343940257/2500000000 : ℝ)*X 0 1+(2687880527/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1180_box_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((1059264327/2000000000 : ℝ)*X 1 0+(-532755517/2500000000 : ℝ)*X 1 1+(5375760847/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1180_box_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((529632207/1000000000 : ℝ)*X 2 0+(671970063/1250000000 : ℝ)*X 2 1+(-532755487/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1180_box_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((2233246479/5000000000 : ℝ)*X 0 0+(4307859887/10000000000 : ℝ)*X 0 1+(269241227/625000000 : ℝ)*X 0 2+(2233246479/5000000000 : ℝ)*X 1 0+(4307859887/10000000000 : ℝ)*X 1 1+(269241227/625000000 : ℝ)*X 1 2+(2233246479/5000000000 : ℝ)*X 2 0+(4307859887/10000000000 : ℝ)*X 2 1+(269241227/625000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1180_box_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-2275882481/10000000000 : ℝ)*X 0 0+(5281607881/10000000000 : ℝ)*X 0 1+(330100491/625000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1180_box_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((26813921/50000000 : ℝ)*X 1 0+(-1084084939/5000000000 : ℝ)*X 1 1+(5281607863/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1180_box_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((5362784287/10000000000 : ℝ)*X 2 0+(2640803933/5000000000 : ℝ)*X 2 1+(-542042439/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1180_box_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((4251828551/10000000000 : ℝ)*X 0 0+(4415171367/10000000000 : ℝ)*X 0 1+(4415171461/10000000000 : ℝ)*X 0 2+(4251828551/10000000000 : ℝ)*X 1 0+(4415171367/10000000000 : ℝ)*X 1 1+(4415171461/10000000000 : ℝ)*X 1 2+(4251828551/10000000000 : ℝ)*X 2 0+(4415171367/10000000000 : ℝ)*X 2 1+(4415171461/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1180_box_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp8 : ((-1111499613/5000000000 : ℝ)*X 0 0+(5217501957/10000000000 : ℝ)*X 0 1+(336585759/625000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1180_box_8 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp9 : ((5289534467/10000000000 : ℝ)*X 1 0+(-531790293/2500000000 : ℝ)*X 1 1+(5385371703/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1180_box_9 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp10 : ((5289534343/10000000000 : ℝ)*X 2 0+(2692685617/5000000000 : ℝ)*X 2 1+(-2127161971/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1180_box_10 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp11 : ((448813273/1000000000 : ℝ)*X 0 0+(4296899363/10000000000 : ℝ)*X 0 1+(2148449661/5000000000 : ℝ)*X 0 2+(448813273/1000000000 : ℝ)*X 1 0+(4296899363/10000000000 : ℝ)*X 1 1+(2148449661/5000000000 : ℝ)*X 1 2+(448813273/1000000000 : ℝ)*X 2 0+(4296899363/10000000000 : ℝ)*X 2 1+(2148449661/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1180_box_11 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp12 : ((-2076375391/10000000000 : ℝ)*X 0 0+(5438615711/10000000000 : ℝ)*X 0 1+(5273552893/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1180_box_12 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp13 : ((5368468393/10000000000 : ℝ)*X 1 0+(-8685163/40000000 : ℝ)*X 1 1+(263677639/500000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1180_box_13 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp14 : ((5368468537/10000000000 : ℝ)*X 2 0+(2636776283/5000000000 : ℝ)*X 2 1+(-2171290841/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1180_box_14 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp15 : ((4233232057/10000000000 : ℝ)*X 0 0+(1106086847/2500000000 : ℝ)*X 0 1+(553043391/1250000000 : ℝ)*X 0 2+(4233232057/10000000000 : ℝ)*X 1 0+(1106086847/2500000000 : ℝ)*X 1 1+(553043391/1250000000 : ℝ)*X 1 2+(4233232057/10000000000 : ℝ)*X 2 0+(1106086847/2500000000 : ℝ)*X 2 1+(553043391/1250000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1180_box_15 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  refine ⟨?_,?_,?_,?_⟩
  ·
    have hcertificate_margin : (-15559/25000 : ℝ) ≤ (-69157039271888081661302800077519/111125000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (24888517/50000000000000 : ℝ)*(upper0) + (366313/4000000000000 : ℝ)*(lower1) + (39324407/50000000000000 : ℝ)*(lower2) + (780647/6250000000000 : ℝ)*(lower3) + (3952187482280759/100000000000000 : ℝ)*(major0) + (3952187482280759/100000000000000 : ℝ)*(major1) + (3952187482280759/100000000000000 : ℝ)*(major2) + (228308727/100000000000000 : ℝ)*(sp3) + (66176375838761/1250000000000 : ℝ)*(sp4) + (1323527686351969/25000000000000 : ℝ)*(sp5) + (529405341145623/10000000000000 : ℝ)*(sp6) + (657752127390407/25000000000000 : ℝ)*(sp7) + (169576749/25000000000000 : ℝ)*(sp8) + (57333951647/100000000000000 : ℝ)*(sp14) + (1315504368935177/50000000000000 : ℝ)*(f.failure) + (1323527686351969/25000000000000 : ℝ)*(f.sum) + (84264148246163/13335000000000000000000000000 : ℝ)*base66 + (5714881505320659173/666750000000000000000000000000000 : ℝ)*base68 + (6564770327478909173/666750000000000000000000000000000 : ℝ)*base70 + (5407028973230409173/666750000000000000000000000000000 : ℝ)*base72 + (6150383101157/3333750000000000000000000000 : ℝ)*base74 + (8386662224835909173/666750000000000000000000000000000 : ℝ)*base76 + (15316753700001159173/666750000000000000000000000000000 : ℝ)*base78 + (5803329179898159173/666750000000000000000000000000000 : ℝ)*base80 + (19403645445227/3333750000000000000000000000 : ℝ)*base82 + (1/100000000000000 : ℝ)*base87 + (43570879/5000000000000000000000 : ℝ)*base90 + (43570879/5000000000000000000000 : ℝ)*base92 + (43570879/5000000000000000000000 : ℝ)*base94 + (1/100000000000000 : ℝ)*base95 + hcertificate_margin
  ·
    have hcertificate_margin : (1854/3125 : ℝ) ≤ (32965547376766339195332198445333/55562500000000000000000000000000 : ℝ) := by norm_num
    linear_combination (7832563/12500000000000 : ℝ)*(upper0) + (13651117/25000000000000 : ℝ)*(upper3) + (21086009/10000000000000 : ℝ)*(upper4) + (2008477640255039/50000000000000 : ℝ)*(major0) + (2008477640255039/50000000000000 : ℝ)*(major1) + (2008477640255039/50000000000000 : ℝ)*(major2) + (333750446041393/6250000000000 : ℝ)*(sp0) + (533983530735433/10000000000000 : ℝ)*(sp1) + (533980374951573/10000000000000 : ℝ)*(sp2) + (167130535566563/6250000000000 : ℝ)*(sp3) + (1291836749/100000000000000 : ℝ)*(sp8) + (86560572353/50000000000000 : ℝ)*(sp9) + (204678983307/100000000000000 : ℝ)*(sp10) + (36707137081/100000000000000 : ℝ)*(sp11) + (267412527620209/10000000000000 : ℝ)*(f.failure) + (1335002107124759/25000000000000 : ℝ)*(f.sum) + (23222354141587/6667500000000000000000000000 : ℝ)*base65 + (1884564013167620333/333375000000000000000000000000000 : ℝ)*base68 + (808064459991129667/333375000000000000000000000000000 : ℝ)*base69 + (1546650605053629667/333375000000000000000000000000000 : ℝ)*base71 + (80004961590031/13335000000000000000000000000 : ℝ)*base74 + (188566910026370333/333375000000000000000000000000000 : ℝ)*base76 + (266536561130754667/333375000000000000000000000000000 : ℝ)*base77 + (13955752811961504667/333375000000000000000000000000000 : ℝ)*base79 + (26378303002679/13335000000000000000000000000 : ℝ)*base81 + (1/100000000000000 : ℝ)*base83 + (1/100000000000000 : ℝ)*base87 + (3335657/1000000000000000000000 : ℝ)*base89 + (3335657/1000000000000000000000 : ℝ)*base91 + (3335657/1000000000000000000000 : ℝ)*base93 + (1/100000000000000 : ℝ)*base96 + hcertificate_margin
  ·
    have hcertificate_margin : (19981/25000 : ℝ) ≤ (22204508998078454284679528300891/27781250000000000000000000000000 : ℝ) := by norm_num
    linear_combination (478419341/100000000000000 : ℝ)*(upper0) + (55493493/20000000000000 : ℝ)*(upper1) + (94822281/50000000000000 : ℝ)*(upper2) + (77911543/12500000000000 : ℝ)*(lower5) + (2242239643254997/50000000000000 : ℝ)*(major0) + (2242239643254997/50000000000000 : ℝ)*(major1) + (2242239643254997/50000000000000 : ℝ)*(major2) + (4264602961/2500000000000 : ℝ)*(sp1) + (856720461/4000000000000 : ℝ)*(sp3) + (2875367603/20000000000000 : ℝ)*(sp4) + (2978470834464251/50000000000000 : ℝ)*(sp8) + (5956785461648077/100000000000000 : ℝ)*(sp9) + (5956956045766517/100000000000000 : ℝ)*(sp10) + (746334757176077/25000000000000 : ℝ)*(sp11) + (373170055839479/12500000000000 : ℝ)*(f.failure) + (5956956045766517/100000000000000 : ℝ)*(f.sum) + (26579066320283/13335000000000000000000000000 : ℝ)*base66 + (2582293926878705359/333375000000000000000000000000000 : ℝ)*base68 + (1624442209045205359/333375000000000000000000000000000 : ℝ)*base70 + (3252422029422080359/333375000000000000000000000000000 : ℝ)*base72 + (304342664990603/13335000000000000000000000000 : ℝ)*base74 + (264602144615330359/333375000000000000000000000000000 : ℝ)*base76 + (3366027552337580359/333375000000000000000000000000000 : ℝ)*base78 + (7762433219398419641/333375000000000000000000000000000 : ℝ)*base79 + (13789812476693/13335000000000000000000000000 : ℝ)*base82 + (7045633/1250000000000000000000 : ℝ)*base90 + (7045633/1250000000000000000000 : ℝ)*base92 + (7045633/1250000000000000000000 : ℝ)*base94 + (1/100000000000000 : ℝ)*base95 + hcertificate_margin
  ·
    have hcertificate_margin : (-83209/100000 : ℝ) ≤ (-13209060450794764713801124121649/15875000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (203749679/100000000000000 : ℝ)*(lower0) + (2014601/2000000000000 : ℝ)*(lower1) + (26190729/100000000000000 : ℝ)*(lower2) + (29145369/100000000000000 : ℝ)*(lower3) + (1182041/2500000000000 : ℝ)*(lower4) + (4519673516741531/100000000000000 : ℝ)*(major0) + (4519673516741531/100000000000000 : ℝ)*(major1) + (4519673516741531/100000000000000 : ℝ)*(major2) + (34771434193/20000000000000 : ℝ)*(sp5) + (182217615989/50000000000000 : ℝ)*(sp6) + (605829301349093/10000000000000 : ℝ)*(sp12) + (1211623831263993/20000000000000 : ℝ)*(sp13) + (757241072282369/12500000000000 : ℝ)*(sp14) + (150439478999689/5000000000000 : ℝ)*(sp15) + (150439478999689/5000000000000 : ℝ)*(f.failure) + (605829301349093/10000000000000 : ℝ)*(f.sum) + (679489016339353/13335000000000000000000000000 : ℝ)*base65 + (4699090676772676543/666750000000000000000000000000000 : ℝ)*base67 + (7485454622067676543/666750000000000000000000000000000 : ℝ)*base69 + (18413620222036426543/666750000000000000000000000000000 : ℝ)*base71 + (62501438075297/13335000000000000000000000000 : ℝ)*base74 + (7012217363766073457/666750000000000000000000000000000 : ℝ)*base76 + (15437813121602323457/666750000000000000000000000000000 : ℝ)*base78 + (8821200176060176543/666750000000000000000000000000000 : ℝ)*base79 + (117283181203997/13335000000000000000000000000 : ℝ)*base82 + (5074303/500000000000000000000 : ℝ)*base90 + (5074303/500000000000000000000 : ℝ)*base92 + (5074303/500000000000000000000 : ℝ)*base94 + hcertificate_margin
theorem rectangle_w1180_box (p A d : ℝ) (hA : A ≤ 3) (hpa : (2093/512 : ℝ) ≤ p) (hpb : p ≤ (8373/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (150215673/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (1407/10000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11403/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(15559/25000 : ℝ) ≤ X j i ∧ X j i ≤ -(1854/3125 : ℝ) else (19981/25000 : ℝ) ≤ X j i ∧ X j i ≤ (83209/100000 : ℝ) := by
  exact frame_box_of_interval_base (base_rectangle_w1180_box p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
theorem rectangle_block_w1180_b3 (p A d : ℝ) (hA : A ≤ 3) (hpa : (2093/512 : ℝ) ≤ p) (hpb : p ≤ (8373/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (150215673/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (1407/10000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11403/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(15559/25000 : ℝ) ≤ X j i ∧ X j i ≤ -(1854/3125 : ℝ) else (19981/25000 : ℝ) ≤ X j i ∧ X j i ≤ (83209/100000 : ℝ) := by
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have h0 := rectangle_w1180_box p A d hA hpa hpb X hX hsign hratio hlower
  exact h0
end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem solution (p A d : ℝ) (hA : A ≤ 3) (hpa : (2093/512 : ℝ) ≤ p) (hpb : p ≤ (8373/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (150215673/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (1407/10000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11403/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(15559/25000 : ℝ) ≤ X j i ∧ X j i ≤ -(1854/3125 : ℝ) else (19981/25000 : ℝ) ≤ X j i ∧ X j i ≤ (83209/100000 : ℝ) := by
  exact HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1180_b3 p A d hA hpa hpb X hX hsign hratio hlower

#print axioms solution
