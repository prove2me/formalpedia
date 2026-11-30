-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1723_b1
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-29T02:00:19.041281+00:00
-- url     : https://prove2.me/submissions/2d3d868b-e0f8-4daf-8ec6-be1cfb683bc8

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
theorem support_rectangle_w1723_s3_0 (p : ℝ) (hpa : (5399/1024 : ℝ) ≤ p) (hpb : p ≤ (5407/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-273291879/2000000000 : ℝ)*x 0 + (1365463337/2500000000 : ℝ)*x 1 + (1027946147/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (273291879/2000000000 : ℝ)^5407 ≤ (8583141107047/100000000000000 : ℝ)^4383 := by
    have hnat : (273291879 : ℕ)^5407*100000000000000^4383 ≤ 8583141107047^4383*2000000000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      273291879 2000000000 8583141107047 100000000000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1365463337/2500000000 : ℝ)^5407 ≤ (47421447336609/100000000000000 : ℝ)^4383 := by
    have hnat : (1365463337 : ℕ)^5407*100000000000000^4383 ≤ 47421447336609^4383*2500000000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1365463337 2500000000 47421447336609 100000000000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1027946147/2000000000 : ℝ)^5407 ≤ (10998852885177/25000000000000 : ℝ)^4383 := by
    have hnat : (1027946147 : ℕ)^5407*25000000000000^4383 ≤ 10998852885177^4383*2000000000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1027946147 2000000000 10998852885177 25000000000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (5407/1024 : ℝ)) 5407 4383 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-273291879/2000000000 : ℝ), (1365463337/2500000000 : ℝ), (1027946147/2000000000 : ℝ)] ![(8583141107047/100000000000000 : ℝ), (47421447336609/100000000000000 : ℝ), (10998852885177/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-273291879/2000000000 : ℝ)|^5407 ≤ (8583141107047/100000000000000 : ℝ)^4383
        have hw : |(-273291879/2000000000 : ℝ)|=(273291879/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1365463337/2500000000 : ℝ)|^5407 ≤ (47421447336609/100000000000000 : ℝ)^4383
        have hw : |(1365463337/2500000000 : ℝ)|=(1365463337/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1027946147/2000000000 : ℝ)|^5407 ≤ (10998852885177/25000000000000 : ℝ)^4383
        have hw : |(1027946147/2000000000 : ℝ)|=(1027946147/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1723_s3_1 (p : ℝ) (hpa : (5399/1024 : ℝ) ≤ p) (hpb : p ≤ (5407/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5339146029/10000000000 : ℝ)*x 0 + (-1533313791/10000000000 : ℝ)*x 1 + (513973077/1000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5339146029/10000000000 : ℝ)^5407 ≤ (23055314883301/50000000000000 : ℝ)^4383 := by
    have hnat : (5339146029 : ℕ)^5407*50000000000000^4383 ≤ 23055314883301^4383*10000000000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5339146029 10000000000 23055314883301 50000000000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1533313791/10000000000 : ℝ)^5407 ≤ (9893958309521/100000000000000 : ℝ)^4383 := by
    have hnat : (1533313791 : ℕ)^5407*100000000000000^4383 ≤ 9893958309521^4383*10000000000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1533313791 10000000000 9893958309521 100000000000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (513973077/1000000000 : ℝ)^5407 ≤ (43995411910297/100000000000000 : ℝ)^4383 := by
    have hnat : (513973077 : ℕ)^5407*100000000000000^4383 ≤ 43995411910297^4383*1000000000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      513973077 1000000000 43995411910297 100000000000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (5407/1024 : ℝ)) 5407 4383 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5339146029/10000000000 : ℝ), (-1533313791/10000000000 : ℝ), (513973077/1000000000 : ℝ)] ![(23055314883301/50000000000000 : ℝ), (9893958309521/100000000000000 : ℝ), (43995411910297/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5339146029/10000000000 : ℝ)|^5407 ≤ (23055314883301/50000000000000 : ℝ)^4383
        have hw : |(5339146029/10000000000 : ℝ)|=(5339146029/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1533313791/10000000000 : ℝ)|^5407 ≤ (9893958309521/100000000000000 : ℝ)^4383
        have hw : |(-1533313791/10000000000 : ℝ)|=(1533313791/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(513973077/1000000000 : ℝ)|^5407 ≤ (43995411910297/100000000000000 : ℝ)^4383
        have hw : |(513973077/1000000000 : ℝ)|=(513973077/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1723_s3_2 (p : ℝ) (hpa : (5399/1024 : ℝ) ≤ p) (hpb : p ≤ (5407/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5339146079/10000000000 : ℝ)*x 0 + (205589229/400000000 : ℝ)*x 1 + (-191664223/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5339146079/10000000000 : ℝ)^5407 ≤ (5763828787413/12500000000000 : ℝ)^4383 := by
    have hnat : (5339146079 : ℕ)^5407*12500000000000^4383 ≤ 5763828787413^4383*10000000000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5339146079 10000000000 5763828787413 12500000000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (205589229/400000000 : ℝ)^5407 ≤ (4399541143511/10000000000000 : ℝ)^4383 := by
    have hnat : (205589229 : ℕ)^5407*10000000000000^4383 ≤ 4399541143511^4383*400000000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      205589229 400000000 4399541143511 10000000000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (191664223/1250000000 : ℝ)^5407 ≤ (9893958253799/100000000000000 : ℝ)^4383 := by
    have hnat : (191664223 : ℕ)^5407*100000000000000^4383 ≤ 9893958253799^4383*1250000000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      191664223 1250000000 9893958253799 100000000000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (5407/1024 : ℝ)) 5407 4383 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5339146079/10000000000 : ℝ), (205589229/400000000 : ℝ), (-191664223/1250000000 : ℝ)] ![(5763828787413/12500000000000 : ℝ), (4399541143511/10000000000000 : ℝ), (9893958253799/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5339146079/10000000000 : ℝ)|^5407 ≤ (5763828787413/12500000000000 : ℝ)^4383
        have hw : |(5339146079/10000000000 : ℝ)|=(5339146079/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(205589229/400000000 : ℝ)|^5407 ≤ (4399541143511/10000000000000 : ℝ)^4383
        have hw : |(205589229/400000000 : ℝ)|=(205589229/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-191664223/1250000000 : ℝ)|^5407 ≤ (9893958253799/100000000000000 : ℝ)^4383
        have hw : |(-191664223/1250000000 : ℝ)|=(191664223/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1723_s3_3 (p : ℝ) (hpa : (5399/1024 : ℝ) ≤ p) (hpb : p ≤ (5407/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (2044182267/5000000000 : ℝ)*x 0 + (3624833289/10000000000 : ℝ)*x 1 + (1146621157/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2044182267/5000000000 : ℝ)^5407 ≤ (33173857422977/100000000000000 : ℝ)^4383 := by
    have hnat : (2044182267 : ℕ)^5407*100000000000000^4383 ≤ 33173857422977^4383*5000000000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2044182267 5000000000 33173857422977 100000000000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3624833289/10000000000 : ℝ)^5407 ≤ (2859726704897/10000000000000 : ℝ)^4383 := by
    have hnat : (3624833289 : ℕ)^5407*10000000000000^4383 ≤ 2859726704897^4383*10000000000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3624833289 10000000000 2859726704897 10000000000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1146621157/2500000000 : ℝ)^5407 ≤ (149331544963/390625000000 : ℝ)^4383 := by
    have hnat : (1146621157 : ℕ)^5407*390625000000^4383 ≤ 149331544963^4383*2500000000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1146621157 2500000000 149331544963 390625000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (5407/1024 : ℝ)) 5407 4383 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2044182267/5000000000 : ℝ), (3624833289/10000000000 : ℝ), (1146621157/2500000000 : ℝ)] ![(33173857422977/100000000000000 : ℝ), (2859726704897/10000000000000 : ℝ), (149331544963/390625000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2044182267/5000000000 : ℝ)|^5407 ≤ (33173857422977/100000000000000 : ℝ)^4383
        have hw : |(2044182267/5000000000 : ℝ)|=(2044182267/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3624833289/10000000000 : ℝ)|^5407 ≤ (2859726704897/10000000000000 : ℝ)^4383
        have hw : |(3624833289/10000000000 : ℝ)|=(3624833289/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1146621157/2500000000 : ℝ)|^5407 ≤ (149331544963/390625000000 : ℝ)^4383
        have hw : |(1146621157/2500000000 : ℝ)|=(1146621157/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1723_s3_4 (p : ℝ) (hpa : (5399/1024 : ℝ) ≤ p) (hpb : p ≤ (5407/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-683301633/5000000000 : ℝ)*x 0 + (5143338683/10000000000 : ℝ)*x 1 + (5458191613/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (683301633/5000000000 : ℝ)^5407 ≤ (8584255948283/100000000000000 : ℝ)^4383 := by
    have hnat : (683301633 : ℕ)^5407*100000000000000^4383 ≤ 8584255948283^4383*5000000000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      683301633 5000000000 8584255948283 100000000000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5143338683/10000000000 : ℝ)^5407 ≤ (44033513542257/100000000000000 : ℝ)^4383 := by
    have hnat : (5143338683 : ℕ)^5407*100000000000000^4383 ≤ 44033513542257^4383*10000000000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5143338683 10000000000 44033513542257 100000000000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5458191613/10000000000 : ℝ)^5407 ≤ (47382230499807/100000000000000 : ℝ)^4383 := by
    have hnat : (5458191613 : ℕ)^5407*100000000000000^4383 ≤ 47382230499807^4383*10000000000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5458191613 10000000000 47382230499807 100000000000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (5407/1024 : ℝ)) 5407 4383 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-683301633/5000000000 : ℝ), (5143338683/10000000000 : ℝ), (5458191613/10000000000 : ℝ)] ![(8584255948283/100000000000000 : ℝ), (44033513542257/100000000000000 : ℝ), (47382230499807/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-683301633/5000000000 : ℝ)|^5407 ≤ (8584255948283/100000000000000 : ℝ)^4383
        have hw : |(-683301633/5000000000 : ℝ)|=(683301633/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5143338683/10000000000 : ℝ)|^5407 ≤ (44033513542257/100000000000000 : ℝ)^4383
        have hw : |(5143338683/10000000000 : ℝ)|=(5143338683/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5458191613/10000000000 : ℝ)|^5407 ≤ (47382230499807/100000000000000 : ℝ)^4383
        have hw : |(5458191613/10000000000 : ℝ)|=(5458191613/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1723_s3_5 (p : ℝ) (hpa : (5399/1024 : ℝ) ≤ p) (hpb : p ≤ (5407/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5252920031/10000000000 : ℝ)*x 0 + (-15185659/125000000 : ℝ)*x 1 + (5458191923/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5252920031/10000000000 : ℝ)^5407 ≤ (45193715169723/100000000000000 : ℝ)^4383 := by
    have hnat : (5252920031 : ℕ)^5407*100000000000000^4383 ≤ 45193715169723^4383*10000000000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5252920031 10000000000 45193715169723 100000000000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (15185659/125000000 : ℝ)^5407 ≤ (928006375199/12500000000000 : ℝ)^4383 := by
    have hnat : (15185659 : ℕ)^5407*12500000000000^4383 ≤ 928006375199^4383*125000000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      15185659 125000000 928006375199 12500000000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5458191923/10000000000 : ℝ)^5407 ≤ (47382233819617/100000000000000 : ℝ)^4383 := by
    have hnat : (5458191923 : ℕ)^5407*100000000000000^4383 ≤ 47382233819617^4383*10000000000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5458191923 10000000000 47382233819617 100000000000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (5407/1024 : ℝ)) 5407 4383 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5252920031/10000000000 : ℝ), (-15185659/125000000 : ℝ), (5458191923/10000000000 : ℝ)] ![(45193715169723/100000000000000 : ℝ), (928006375199/12500000000000 : ℝ), (47382233819617/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5252920031/10000000000 : ℝ)|^5407 ≤ (45193715169723/100000000000000 : ℝ)^4383
        have hw : |(5252920031/10000000000 : ℝ)|=(5252920031/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-15185659/125000000 : ℝ)|^5407 ≤ (928006375199/12500000000000 : ℝ)^4383
        have hw : |(-15185659/125000000 : ℝ)|=(15185659/125000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5458191923/10000000000 : ℝ)|^5407 ≤ (47382233819617/100000000000000 : ℝ)^4383
        have hw : |(5458191923/10000000000 : ℝ)|=(5458191923/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1723_s3_6 (p : ℝ) (hpa : (5399/1024 : ℝ) ≤ p) (hpb : p ≤ (5407/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (65661501/125000000 : ℝ)*x 0 + (5458191833/10000000000 : ℝ)*x 1 + (-607426389/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (65661501/125000000 : ℝ)^5407 ≤ (11298428922447/25000000000000 : ℝ)^4383 := by
    have hnat : (65661501 : ℕ)^5407*25000000000000^4383 ≤ 11298428922447^4383*125000000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      65661501 125000000 11298428922447 25000000000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5458191833/10000000000 : ℝ)^5407 ≤ (47382232855801/100000000000000 : ℝ)^4383 := by
    have hnat : (5458191833 : ℕ)^5407*100000000000000^4383 ≤ 47382232855801^4383*10000000000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5458191833 10000000000 47382232855801 100000000000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (607426389/5000000000 : ℝ)^5407 ≤ (3712025719421/50000000000000 : ℝ)^4383 := by
    have hnat : (607426389 : ℕ)^5407*50000000000000^4383 ≤ 3712025719421^4383*5000000000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      607426389 5000000000 3712025719421 50000000000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (5407/1024 : ℝ)) 5407 4383 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(65661501/125000000 : ℝ), (5458191833/10000000000 : ℝ), (-607426389/5000000000 : ℝ)] ![(11298428922447/25000000000000 : ℝ), (47382232855801/100000000000000 : ℝ), (3712025719421/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(65661501/125000000 : ℝ)|^5407 ≤ (11298428922447/25000000000000 : ℝ)^4383
        have hw : |(65661501/125000000 : ℝ)|=(65661501/125000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5458191833/10000000000 : ℝ)|^5407 ≤ (47382232855801/100000000000000 : ℝ)^4383
        have hw : |(5458191833/10000000000 : ℝ)|=(5458191833/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-607426389/5000000000 : ℝ)|^5407 ≤ (3712025719421/50000000000000 : ℝ)^4383
        have hw : |(-607426389/5000000000 : ℝ)|=(607426389/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1723_s3_7 (p : ℝ) (hpa : (5399/1024 : ℝ) ≤ p) (hpb : p ≤ (5407/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (4088793609/10000000000 : ℝ)*x 0 + (2287856871/5000000000 : ℝ)*x 1 + (3635764591/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4088793609/10000000000 : ℝ)^5407 ≤ (33178152488523/100000000000000 : ℝ)^4383 := by
    have hnat : (4088793609 : ℕ)^5407*100000000000000^4383 ≤ 33178152488523^4383*10000000000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4088793609 10000000000 33178152488523 100000000000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2287856871/5000000000 : ℝ)^5407 ≤ (7623630969259/20000000000000 : ℝ)^4383 := by
    have hnat : (2287856871 : ℕ)^5407*20000000000000^4383 ≤ 7623630969259^4383*5000000000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2287856871 5000000000 7623630969259 20000000000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3635764591/10000000000 : ℝ)^5407 ≤ (28703692654957/100000000000000 : ℝ)^4383 := by
    have hnat : (3635764591 : ℕ)^5407*100000000000000^4383 ≤ 28703692654957^4383*10000000000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3635764591 10000000000 28703692654957 100000000000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (5407/1024 : ℝ)) 5407 4383 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4088793609/10000000000 : ℝ), (2287856871/5000000000 : ℝ), (3635764591/10000000000 : ℝ)] ![(33178152488523/100000000000000 : ℝ), (7623630969259/20000000000000 : ℝ), (28703692654957/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4088793609/10000000000 : ℝ)|^5407 ≤ (33178152488523/100000000000000 : ℝ)^4383
        have hw : |(4088793609/10000000000 : ℝ)|=(4088793609/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2287856871/5000000000 : ℝ)|^5407 ≤ (7623630969259/20000000000000 : ℝ)^4383
        have hw : |(2287856871/5000000000 : ℝ)|=(2287856871/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(3635764591/10000000000 : ℝ)|^5407 ≤ (28703692654957/100000000000000 : ℝ)^4383
        have hw : |(3635764591/10000000000 : ℝ)|=(3635764591/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1723_s3 (p A d : ℝ) (hA : A ≤ 3) (hpa : (5399/1024 : ℝ) ≤ p) (hpb : p ≤ (5407/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (199267911/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (17007/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (10101/100000 : ℝ)*pair X i i ≤ pair X i h) :
    (2527/25000 : ℝ)*pair X 0 0 ≤ pair X 0 1 ∧ pair X 0 1 ≤ (16999/100000 : ℝ)*pair X 0 0 := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (17007/100000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (10101/100000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (17007/100000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (10101/100000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (17007/100000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (10101/100000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (17007/100000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (10101/100000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (17007/100000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (10101/100000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (17007/100000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (10101/100000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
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
  have hpowlo : (10101/100000 : ℝ) ^ (5399/1024 : ℝ) ≤ (281526993896947/50000000000000000000 : ℝ) := by
    have hpowers : (10101/100000 : ℝ)^5399 ≤ (281526993896947/50000000000000000000 : ℝ)^1024 := by
      have hnat : (10101 : ℕ)^5399*50000000000000000000^1024 ≤ 281526993896947^1024*100000^5399 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        10101 100000 281526993896947 50000000000000000000 5399 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (10101/100000 : ℝ)) (X := (281526993896947/50000000000000000000 : ℝ)) (by norm_num) (by norm_num) 5399 1024 (by norm_num) hpowers
    exact h
  have hpowhi : (17007/100000 : ℝ) ^ (5399/1024 : ℝ) ≤ (4390203664629843/50000000000000000000 : ℝ) := by
    have hpowers : (17007/100000 : ℝ)^5399 ≤ (4390203664629843/50000000000000000000 : ℝ)^1024 := by
      have hnat : (17007 : ℕ)^5399*50000000000000000000^1024 ≤ 4390203664629843^1024*100000^5399 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        17007 100000 4390203664629843 50000000000000000000 5399 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (17007/100000 : ℝ)) (X := (4390203664629843/50000000000000000000 : ℝ)) (by norm_num) (by norm_num) 5399 1024 (by norm_num) hpowers
    exact h
  have hcorner00 : (25000281526993896947/25000000000000000000 : ℝ) ≤ (80000170865613/80000000000000 : ℝ) ^ (5399/1024 : ℝ) := by
    have hpowers : (25000281526993896947/25000000000000000000 : ℝ)^1024 ≤ (80000170865613/80000000000000 : ℝ)^5399 := by
      have hnat : (25000281526993896947 : ℕ)^1024*80000000000000^5399 ≤ 80000170865613^5399*25000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        25000281526993896947 25000000000000000000 80000170865613 80000000000000 1024 5399 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (80000170865613/80000000000000 : ℝ)) (X := (25000281526993896947/25000000000000000000 : ℝ)) (by norm_num) 5399 1024 (by norm_num) hpowers
    exact h
  have hcorner10 : (5000467173065852679/5000000000000000000 : ℝ) ≤ (10000177205819737/10000000000000000 : ℝ) ^ (5399/1024 : ℝ) := by
    have hpowers : (5000467173065852679/5000000000000000000 : ℝ)^1024 ≤ (10000177205819737/10000000000000000 : ℝ)^5399 := by
      have hnat : (5000467173065852679 : ℕ)^1024*10000000000000000^5399 ≤ 10000177205819737^5399*5000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        5000467173065852679 5000000000000000000 10000177205819737 10000000000000000 1024 5399 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10000177205819737/10000000000000000 : ℝ)) (X := (5000467173065852679/5000000000000000000 : ℝ)) (by norm_num) 5399 1024 (by norm_num) hpowers
    exact h
  have hcorner11 : (25004390203664629843/25000000000000000000 : ℝ) ≤ (10000333053437849/10000000000000000 : ℝ) ^ (5399/1024 : ℝ) := by
    have hpowers : (25004390203664629843/25000000000000000000 : ℝ)^1024 ≤ (10000333053437849/10000000000000000 : ℝ)^5399 := by
      have hnat : (25004390203664629843 : ℕ)^1024*10000000000000000^5399 ≤ 10000333053437849^5399*25000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        25004390203664629843 25000000000000000000 10000333053437849 10000000000000000 1024 5399 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10000333053437849/10000000000000000 : ℝ)) (X := (25004390203664629843/25000000000000000000 : ℝ)) (by norm_num) 5399 1024 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(281526993896947/50000000000000000000 : ℝ) ≤ ((11509499844359887271/11510000000000000000 : ℝ)+2*(2435119033/10790625000000 : ℝ)*(10101/100000 : ℝ))^(5399/1024 : ℝ) := by
    rw [show (11509499844359887271/11510000000000000000 : ℝ)+2*(2435119033/10790625000000 : ℝ)*(10101/100000 : ℝ)=(80000170865613/80000000000000 : ℝ) by norm_num, show 1+2*(281526993896947/50000000000000000000 : ℝ)=(25000281526993896947/25000000000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(4390203664629843/50000000000000000000 : ℝ)+(281526993896947/50000000000000000000 : ℝ) ≤ ((11509499844359887271/11510000000000000000 : ℝ)+(2435119033/10790625000000 : ℝ)*((17007/100000 : ℝ)+(10101/100000 : ℝ)))^(5399/1024 : ℝ) := by
    rw [show (11509499844359887271/11510000000000000000 : ℝ)+(2435119033/10790625000000 : ℝ)*((17007/100000 : ℝ)+(10101/100000 : ℝ))=(10000177205819737/10000000000000000 : ℝ) by norm_num, show 1+(4390203664629843/50000000000000000000 : ℝ)+(281526993896947/50000000000000000000 : ℝ)=(5000467173065852679/5000000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(4390203664629843/50000000000000000000 : ℝ) ≤ ((11509499844359887271/11510000000000000000 : ℝ)+2*(2435119033/10790625000000 : ℝ)*(17007/100000 : ℝ))^(5399/1024 : ℝ) := by
    rw [show (11509499844359887271/11510000000000000000 : ℝ)+2*(2435119033/10790625000000 : ℝ)*(17007/100000 : ℝ)=(10000333053437849/10000000000000000 : ℝ) by norm_num, show 1+2*(4390203664629843/50000000000000000000 : ℝ)=(25004390203664629843/25000000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (11509499844359887271/11510000000000000000 : ℝ)*(X 1 0+X 2 0)+(2435119033/10790625000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (5399/1024 : ℝ)) (lo := (10101/100000 : ℝ)) (hi := (17007/100000 : ℝ)) (c := (11509499844359887271/11510000000000000000 : ℝ)) (alpha := (2435119033/10790625000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (11509499844359887271/11510000000000000000 : ℝ)*(X 0 1+X 2 1)+(2435119033/10790625000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (5399/1024 : ℝ)) (lo := (10101/100000 : ℝ)) (hi := (17007/100000 : ℝ)) (c := (11509499844359887271/11510000000000000000 : ℝ)) (alpha := (2435119033/10790625000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (11509499844359887271/11510000000000000000 : ℝ)*(X 0 2+X 1 2)+(2435119033/10790625000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (5399/1024 : ℝ)) (lo := (10101/100000 : ℝ)) (hi := (17007/100000 : ℝ)) (c := (11509499844359887271/11510000000000000000 : ℝ)) (alpha := (2435119033/10790625000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-273291879/2000000000 : ℝ)*X 0 0+(1365463337/2500000000 : ℝ)*X 0 1+(1027946147/2000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1723_s3_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((5339146029/10000000000 : ℝ)*X 1 0+(-1533313791/10000000000 : ℝ)*X 1 1+(513973077/1000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1723_s3_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((5339146079/10000000000 : ℝ)*X 2 0+(205589229/400000000 : ℝ)*X 2 1+(-191664223/1250000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1723_s3_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((2044182267/5000000000 : ℝ)*X 0 0+(3624833289/10000000000 : ℝ)*X 0 1+(1146621157/2500000000 : ℝ)*X 0 2+(2044182267/5000000000 : ℝ)*X 1 0+(3624833289/10000000000 : ℝ)*X 1 1+(1146621157/2500000000 : ℝ)*X 1 2+(2044182267/5000000000 : ℝ)*X 2 0+(3624833289/10000000000 : ℝ)*X 2 1+(1146621157/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1723_s3_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-683301633/5000000000 : ℝ)*X 0 0+(5143338683/10000000000 : ℝ)*X 0 1+(5458191613/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1723_s3_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((5252920031/10000000000 : ℝ)*X 1 0+(-15185659/125000000 : ℝ)*X 1 1+(5458191923/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1723_s3_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((65661501/125000000 : ℝ)*X 2 0+(5458191833/10000000000 : ℝ)*X 2 1+(-607426389/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1723_s3_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((4088793609/10000000000 : ℝ)*X 0 0+(2287856871/5000000000 : ℝ)*X 0 1+(3635764591/10000000000 : ℝ)*X 0 2+(4088793609/10000000000 : ℝ)*X 1 0+(2287856871/5000000000 : ℝ)*X 1 1+(3635764591/10000000000 : ℝ)*X 1 2+(4088793609/10000000000 : ℝ)*X 2 0+(2287856871/5000000000 : ℝ)*X 2 1+(3635764591/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1723_s3_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  simp only [pair0,Pi.add_apply]
  constructor
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (804209031420765993906421749/287750000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (390181823/100000000000000 : ℝ)*(base19) + (24788699/6250000000000 : ℝ)*(base23) + (12085079/100000000000000 : ℝ)*(lower2) + (65849791/100000000000000 : ℝ)*(upper3) + (58065657/100000000000000 : ℝ)*(upper5) + (1036074244443873/50000000000000 : ℝ)*(major0) + (1036074244443873/50000000000000 : ℝ)*(major1) + (1036074244443873/50000000000000 : ℝ)*(major2) + (1552205992939473/50000000000000 : ℝ)*(sp0) + (1552207911994221/50000000000000 : ℝ)*(sp1) + (3104415817551081/100000000000000 : ℝ)*(sp2) + (519939612521601/50000000000000 : ℝ)*(sp3) + (2114145659/50000000000000 : ℝ)*(sp4) + (1445401397/100000000000000 : ℝ)*(sp7) + (519940335222299/50000000000000 : ℝ)*(f.failure) + (388052026771283/12500000000000 : ℝ)*(f.sum) + (5930007153427/5755000000000000000000000000 : ℝ)*base65 + (913417830769240583/575500000000000000000000000000000 : ℝ)*base67 + (2048300478392259417/575500000000000000000000000000000 : ℝ)*base70 + (2334101105658259417/575500000000000000000000000000000 : ℝ)*base72 + (107018934221/2877500000000000000000000000 : ℝ)*base73 + (5212306878140259417/575500000000000000000000000000000 : ℝ)*base76 + (3157800677976240583/575500000000000000000000000000000 : ℝ)*base77 + (2814324904117259417/575500000000000000000000000000000 : ℝ)*base80 + (38307553296553/5755000000000000000000000000 : ℝ)*base82 + (1/100000000000000 : ℝ)*base85 + (1/100000000000000 : ℝ)*base87 + (57652611/5000000000000000000000 : ℝ)*base90 + (57652611/5000000000000000000000 : ℝ)*base92 + (57652611/5000000000000000000000 : ℝ)*base94 + (1/100000000000000 : ℝ)*base95 + hcertificate_margin
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (185242866797378363922854977/71937500000000000000000000000000 : ℝ) := by norm_num
    linear_combination (283656811/100000000000000 : ℝ)*(base19) + (194007061/50000000000000 : ℝ)*(base23) + (14017167/10000000000000 : ℝ)*(lower1) + (1741727/5000000000000 : ℝ)*(upper2) + (43559153/50000000000000 : ℝ)*(upper3) + (56381079/100000000000000 : ℝ)*(upper5) + (264997910712329/12500000000000 : ℝ)*(major0) + (264997910712329/12500000000000 : ℝ)*(major1) + (264997910712329/12500000000000 : ℝ)*(major2) + (512690857/100000000000000 : ℝ)*(sp2) + (158804027337377/5000000000000 : ℝ)*(sp4) + (317608026309073/10000000000000 : ℝ)*(sp5) + (3176079646042561/100000000000000 : ℝ)*(sp6) + (53194296940731/5000000000000 : ℝ)*(sp7) + (53194296940731/5000000000000 : ℝ)*(f.failure) + (158804027337377/5000000000000 : ℝ)*(f.sum) + (22184033619323/4316250000000000000000000000 : ℝ)*base65 + (397098667069492477/431625000000000000000000000000000 : ℝ)*base67 + (802478890226992477/431625000000000000000000000000000 : ℝ)*base69 + (2925023288249257523/431625000000000000000000000000000 : ℝ)*base72 + (12112972873099/2158125000000000000000000000 : ℝ)*base73 + (3619860982499257523/431625000000000000000000000000000 : ℝ)*base76 + (557478997462882523/431625000000000000000000000000000 : ℝ)*base78 + (1783900652874757523/431625000000000000000000000000000 : ℝ)*base80 + (56860458969391/8632500000000000000000000000 : ℝ)*base81 + (1/100000000000000 : ℝ)*base85 + (2817059/500000000000000000000 : ℝ)*base90 + (2817059/500000000000000000000 : ℝ)*base92 + (2817059/500000000000000000000 : ℝ)*base94 + hcertificate_margin
theorem rectangle_w1723_s3 (p A d : ℝ) (hA : A ≤ 3) (hpa : (5399/1024 : ℝ) ≤ p) (hpb : p ≤ (5407/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (199267911/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (17007/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (10101/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (2527/25000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (16999/100000 : ℝ)*pair X i i := by
  exact frame_interval_of_base (base_rectangle_w1723_s3 p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 40000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle HlawkaSchatten.DiagonalCutoff6
theorem support_rectangle_w1723_box_0 (p : ℝ) (hpa : (5399/1024 : ℝ) ≤ p) (hpb : p ≤ (5407/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-5287929/50000000 : ℝ)*x 0 + (5410451619/10000000000 : ℝ)*x 1 + (2705225251/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5287929/50000000 : ℝ)^5407 ≤ (6257005428193/100000000000000 : ℝ)^4383 := by
    have hnat : (5287929 : ℕ)^5407*100000000000000^4383 ≤ 6257005428193^4383*50000000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5287929 50000000 6257005428193 100000000000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5410451619/10000000000 : ℝ)^5407 ≤ (4687150324829/10000000000000 : ℝ)^4383 := by
    have hnat : (5410451619 : ℕ)^5407*10000000000000^4383 ≤ 4687150324829^4383*10000000000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5410451619 10000000000 4687150324829 10000000000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2705225251/5000000000 : ℝ)^5407 ≤ (46871491310789/100000000000000 : ℝ)^4383 := by
    have hnat : (2705225251 : ℕ)^5407*100000000000000^4383 ≤ 46871491310789^4383*5000000000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2705225251 5000000000 46871491310789 100000000000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (5407/1024 : ℝ)) 5407 4383 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-5287929/50000000 : ℝ), (5410451619/10000000000 : ℝ), (2705225251/5000000000 : ℝ)] ![(6257005428193/100000000000000 : ℝ), (4687150324829/10000000000000 : ℝ), (46871491310789/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-5287929/50000000 : ℝ)|^5407 ≤ (6257005428193/100000000000000 : ℝ)^4383
        have hw : |(-5287929/50000000 : ℝ)|=(5287929/50000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5410451619/10000000000 : ℝ)|^5407 ≤ (4687150324829/10000000000000 : ℝ)^4383
        have hw : |(5410451619/10000000000 : ℝ)|=(5410451619/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2705225251/5000000000 : ℝ)|^5407 ≤ (46871491310789/100000000000000 : ℝ)^4383
        have hw : |(2705225251/5000000000 : ℝ)|=(2705225251/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1723_box_1 (p : ℝ) (hpa : (5399/1024 : ℝ) ≤ p) (hpb : p ≤ (5407/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (1044932303/2000000000 : ℝ)*x 0 + (-1321293281/10000000000 : ℝ)*x 1 + (270522563/500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1044932303/2000000000 : ℝ)^5407 ≤ (8978795941871/20000000000000 : ℝ)^4383 := by
    have hnat : (1044932303 : ℕ)^5407*20000000000000^4383 ≤ 8978795941871^4383*2000000000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1044932303 2000000000 8978795941871 20000000000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1321293281/10000000000 : ℝ)^5407 ≤ (4117260429351/50000000000000 : ℝ)^4383 := by
    have hnat : (1321293281 : ℕ)^5407*50000000000000^4383 ≤ 4117260429351^4383*10000000000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1321293281 10000000000 4117260429351 50000000000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (270522563/500000000 : ℝ)^5407 ≤ (23435749705809/50000000000000 : ℝ)^4383 := by
    have hnat : (270522563 : ℕ)^5407*50000000000000^4383 ≤ 23435749705809^4383*500000000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      270522563 500000000 23435749705809 50000000000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (5407/1024 : ℝ)) 5407 4383 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1044932303/2000000000 : ℝ), (-1321293281/10000000000 : ℝ), (270522563/500000000 : ℝ)] ![(8978795941871/20000000000000 : ℝ), (4117260429351/50000000000000 : ℝ), (23435749705809/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1044932303/2000000000 : ℝ)|^5407 ≤ (8978795941871/20000000000000 : ℝ)^4383
        have hw : |(1044932303/2000000000 : ℝ)|=(1044932303/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1321293281/10000000000 : ℝ)|^5407 ≤ (4117260429351/50000000000000 : ℝ)^4383
        have hw : |(-1321293281/10000000000 : ℝ)|=(1321293281/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(270522563/500000000 : ℝ)|^5407 ≤ (23435749705809/50000000000000 : ℝ)^4383
        have hw : |(270522563/500000000 : ℝ)|=(270522563/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1723_box_2 (p : ℝ) (hpa : (5399/1024 : ℝ) ≤ p) (hpb : p ≤ (5407/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (6530827/12500000 : ℝ)*x 0 + (541045083/1000000000 : ℝ)*x 1 + (-660646881/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (6530827/12500000 : ℝ)^5407 ≤ (22446990305187/50000000000000 : ℝ)^4383 := by
    have hnat : (6530827 : ℕ)^5407*50000000000000^4383 ≤ 22446990305187^4383*12500000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6530827 12500000 22446990305187 50000000000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (541045083/1000000000 : ℝ)^5407 ≤ (46871494816161/100000000000000 : ℝ)^4383 := by
    have hnat : (541045083 : ℕ)^5407*100000000000000^4383 ≤ 46871494816161^4383*1000000000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      541045083 1000000000 46871494816161 100000000000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (660646881/5000000000 : ℝ)^5407 ≤ (8234524556721/100000000000000 : ℝ)^4383 := by
    have hnat : (660646881 : ℕ)^5407*100000000000000^4383 ≤ 8234524556721^4383*5000000000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      660646881 5000000000 8234524556721 100000000000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (5407/1024 : ℝ)) 5407 4383 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(6530827/12500000 : ℝ), (541045083/1000000000 : ℝ), (-660646881/5000000000 : ℝ)] ![(22446990305187/50000000000000 : ℝ), (46871494816161/100000000000000 : ℝ), (8234524556721/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(6530827/12500000 : ℝ)|^5407 ≤ (22446990305187/50000000000000 : ℝ)^4383
        have hw : |(6530827/12500000 : ℝ)|=(6530827/12500000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(541045083/1000000000 : ℝ)|^5407 ≤ (46871494816161/100000000000000 : ℝ)^4383
        have hw : |(541045083/1000000000 : ℝ)|=(541045083/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-660646881/5000000000 : ℝ)|^5407 ≤ (8234524556721/100000000000000 : ℝ)^4383
        have hw : |(-660646881/5000000000 : ℝ)|=(660646881/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1723_box_3 (p : ℝ) (hpa : (5399/1024 : ℝ) ≤ p) (hpb : p ≤ (5407/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (2234469489/5000000000 : ℝ)*x 0 + (3919126553/10000000000 : ℝ)*x 1 + (1959562597/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2234469489/5000000000 : ℝ)^5407 ≤ (37023861051529/100000000000000 : ℝ)^4383 := by
    have hnat : (2234469489 : ℕ)^5407*100000000000000^4383 ≤ 37023861051529^4383*5000000000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2234469489 5000000000 37023861051529 100000000000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3919126553/10000000000 : ℝ)^5407 ≤ (3936009525013/12500000000000 : ℝ)^4383 := by
    have hnat : (3919126553 : ℕ)^5407*12500000000000^4383 ≤ 3936009525013^4383*10000000000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3919126553 10000000000 3936009525013 12500000000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1959562597/5000000000 : ℝ)^5407 ≤ (31488062730303/100000000000000 : ℝ)^4383 := by
    have hnat : (1959562597 : ℕ)^5407*100000000000000^4383 ≤ 31488062730303^4383*5000000000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1959562597 5000000000 31488062730303 100000000000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (5407/1024 : ℝ)) 5407 4383 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2234469489/5000000000 : ℝ), (3919126553/10000000000 : ℝ), (1959562597/5000000000 : ℝ)] ![(37023861051529/100000000000000 : ℝ), (3936009525013/12500000000000 : ℝ), (31488062730303/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2234469489/5000000000 : ℝ)|^5407 ≤ (37023861051529/100000000000000 : ℝ)^4383
        have hw : |(2234469489/5000000000 : ℝ)|=(2234469489/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3919126553/10000000000 : ℝ)|^5407 ≤ (3936009525013/12500000000000 : ℝ)^4383
        have hw : |(3919126553/10000000000 : ℝ)|=(3919126553/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1959562597/5000000000 : ℝ)|^5407 ≤ (31488062730303/100000000000000 : ℝ)^4383
        have hw : |(1959562597/5000000000 : ℝ)|=(1959562597/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1723_box_4 (p : ℝ) (hpa : (5399/1024 : ℝ) ≤ p) (hpb : p ≤ (5407/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-211970007/1250000000 : ℝ)*x 0 + (5177886533/10000000000 : ℝ)*x 1 + (5177886431/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (211970007/1250000000 : ℝ)^5407 ≤ (5601326154129/50000000000000 : ℝ)^4383 := by
    have hnat : (211970007 : ℕ)^5407*50000000000000^4383 ≤ 5601326154129^4383*1250000000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      211970007 1250000000 5601326154129 50000000000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5177886533/10000000000 : ℝ)^5407 ≤ (44398674378687/100000000000000 : ℝ)^4383 := by
    have hnat : (5177886533 : ℕ)^5407*100000000000000^4383 ≤ 44398674378687^4383*10000000000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5177886533 10000000000 44398674378687 100000000000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5177886431/10000000000 : ℝ)^5407 ≤ (22199336649867/50000000000000 : ℝ)^4383 := by
    have hnat : (5177886431 : ℕ)^5407*50000000000000^4383 ≤ 22199336649867^4383*10000000000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5177886431 10000000000 22199336649867 50000000000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (5407/1024 : ℝ)) 5407 4383 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-211970007/1250000000 : ℝ), (5177886533/10000000000 : ℝ), (5177886431/10000000000 : ℝ)] ![(5601326154129/50000000000000 : ℝ), (44398674378687/100000000000000 : ℝ), (22199336649867/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-211970007/1250000000 : ℝ)|^5407 ≤ (5601326154129/50000000000000 : ℝ)^4383
        have hw : |(-211970007/1250000000 : ℝ)|=(211970007/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5177886533/10000000000 : ℝ)|^5407 ≤ (44398674378687/100000000000000 : ℝ)^4383
        have hw : |(5177886533/10000000000 : ℝ)|=(5177886533/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5177886431/10000000000 : ℝ)|^5407 ≤ (22199336649867/50000000000000 : ℝ)^4383
        have hw : |(5177886431/10000000000 : ℝ)|=(5177886431/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1723_box_5 (p : ℝ) (hpa : (5399/1024 : ℝ) ≤ p) (hpb : p ≤ (5407/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (1345474647/2500000000 : ℝ)*x 0 + (-712230247/5000000000 : ℝ)*x 1 + (5177886401/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1345474647/2500000000 : ℝ)^5407 ≤ (23283271124209/50000000000000 : ℝ)^4383 := by
    have hnat : (1345474647 : ℕ)^5407*50000000000000^4383 ≤ 23283271124209^4383*2500000000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1345474647 2500000000 23283271124209 50000000000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (712230247/5000000000 : ℝ)^5407 ≤ (9034784748711/100000000000000 : ℝ)^4383 := by
    have hnat : (712230247 : ℕ)^5407*100000000000000^4383 ≤ 9034784748711^4383*5000000000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      712230247 5000000000 9034784748711 100000000000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5177886401/10000000000 : ℝ)^5407 ≤ (8879734596479/20000000000000 : ℝ)^4383 := by
    have hnat : (5177886401 : ℕ)^5407*20000000000000^4383 ≤ 8879734596479^4383*10000000000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5177886401 10000000000 8879734596479 20000000000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (5407/1024 : ℝ)) 5407 4383 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1345474647/2500000000 : ℝ), (-712230247/5000000000 : ℝ), (5177886401/10000000000 : ℝ)] ![(23283271124209/50000000000000 : ℝ), (9034784748711/100000000000000 : ℝ), (8879734596479/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1345474647/2500000000 : ℝ)|^5407 ≤ (23283271124209/50000000000000 : ℝ)^4383
        have hw : |(1345474647/2500000000 : ℝ)|=(1345474647/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-712230247/5000000000 : ℝ)|^5407 ≤ (9034784748711/100000000000000 : ℝ)^4383
        have hw : |(-712230247/5000000000 : ℝ)|=(712230247/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5177886401/10000000000 : ℝ)|^5407 ≤ (8879734596479/20000000000000 : ℝ)^4383
        have hw : |(5177886401/10000000000 : ℝ)|=(5177886401/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1723_box_6 (p : ℝ) (hpa : (5399/1024 : ℝ) ≤ p) (hpb : p ≤ (5407/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (538189853/1000000000 : ℝ)*x 0 + (2588943249/5000000000 : ℝ)*x 1 + (-1424460443/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (538189853/1000000000 : ℝ)^5407 ≤ (46566541629331/100000000000000 : ℝ)^4383 := by
    have hnat : (538189853 : ℕ)^5407*100000000000000^4383 ≤ 46566541629331^4383*1000000000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      538189853 1000000000 46566541629331 100000000000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2588943249/5000000000 : ℝ)^5407 ≤ (22199337004229/50000000000000 : ℝ)^4383 := by
    have hnat : (2588943249 : ℕ)^5407*50000000000000^4383 ≤ 22199337004229^4383*5000000000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2588943249 5000000000 22199337004229 50000000000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1424460443/10000000000 : ℝ)^5407 ≤ (1806956869933/20000000000000 : ℝ)^4383 := by
    have hnat : (1424460443 : ℕ)^5407*20000000000000^4383 ≤ 1806956869933^4383*10000000000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1424460443 10000000000 1806956869933 20000000000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (5407/1024 : ℝ)) 5407 4383 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(538189853/1000000000 : ℝ), (2588943249/5000000000 : ℝ), (-1424460443/10000000000 : ℝ)] ![(46566541629331/100000000000000 : ℝ), (22199337004229/50000000000000 : ℝ), (1806956869933/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(538189853/1000000000 : ℝ)|^5407 ≤ (46566541629331/100000000000000 : ℝ)^4383
        have hw : |(538189853/1000000000 : ℝ)|=(538189853/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2588943249/5000000000 : ℝ)|^5407 ≤ (22199337004229/50000000000000 : ℝ)^4383
        have hw : |(2588943249/5000000000 : ℝ)|=(2588943249/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1424460443/10000000000 : ℝ)|^5407 ≤ (1806956869933/20000000000000 : ℝ)^4383
        have hw : |(-1424460443/10000000000 : ℝ)|=(1424460443/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1723_box_7 (p : ℝ) (hpa : (5399/1024 : ℝ) ≤ p) (hpb : p ≤ (5407/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (1845738851/5000000000 : ℝ)*x 0 + (861409719/2000000000 : ℝ)*x 1 + (2153524423/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1845738851/5000000000 : ℝ)^5407 ≤ (7311816456087/25000000000000 : ℝ)^4383 := by
    have hnat : (1845738851 : ℕ)^5407*25000000000000^4383 ≤ 7311816456087^4383*5000000000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1845738851 5000000000 7311816456087 25000000000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (861409719/2000000000 : ℝ)^5407 ≤ (8844091452301/25000000000000 : ℝ)^4383 := by
    have hnat : (861409719 : ℕ)^5407*25000000000000^4383 ≤ 8844091452301^4383*2000000000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      861409719 2000000000 8844091452301 25000000000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2153524423/5000000000 : ℝ)^5407 ≤ (4422046044059/12500000000000 : ℝ)^4383 := by
    have hnat : (2153524423 : ℕ)^5407*12500000000000^4383 ≤ 4422046044059^4383*5000000000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2153524423 5000000000 4422046044059 12500000000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (5407/1024 : ℝ)) 5407 4383 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1845738851/5000000000 : ℝ), (861409719/2000000000 : ℝ), (2153524423/5000000000 : ℝ)] ![(7311816456087/25000000000000 : ℝ), (8844091452301/25000000000000 : ℝ), (4422046044059/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1845738851/5000000000 : ℝ)|^5407 ≤ (7311816456087/25000000000000 : ℝ)^4383
        have hw : |(1845738851/5000000000 : ℝ)|=(1845738851/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(861409719/2000000000 : ℝ)|^5407 ≤ (8844091452301/25000000000000 : ℝ)^4383
        have hw : |(861409719/2000000000 : ℝ)|=(861409719/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2153524423/5000000000 : ℝ)|^5407 ≤ (4422046044059/12500000000000 : ℝ)^4383
        have hw : |(2153524423/5000000000 : ℝ)|=(2153524423/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1723_box_8 (p : ℝ) (hpa : (5399/1024 : ℝ) ≤ p) (hpb : p ≤ (5407/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-1558335567/10000000000 : ℝ)*x 0 + (5005609783/10000000000 : ℝ)*x 1 + (1363165149/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1558335567/10000000000 : ℝ)^5407 ≤ (10093514746709/100000000000000 : ℝ)^4383 := by
    have hnat : (1558335567 : ℕ)^5407*100000000000000^4383 ≤ 10093514746709^4383*10000000000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1558335567 10000000000 10093514746709 100000000000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5005609783/10000000000 : ℝ)^5407 ≤ (21291739877511/50000000000000 : ℝ)^4383 := by
    have hnat : (5005609783 : ℕ)^5407*50000000000000^4383 ≤ 21291739877511^4383*10000000000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5005609783 10000000000 21291739877511 50000000000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1363165149/2500000000 : ℝ)^5407 ≤ (739421960677/1562500000000 : ℝ)^4383 := by
    have hnat : (1363165149 : ℕ)^5407*1562500000000^4383 ≤ 739421960677^4383*2500000000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1363165149 2500000000 739421960677 1562500000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (5407/1024 : ℝ)) 5407 4383 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1558335567/10000000000 : ℝ), (5005609783/10000000000 : ℝ), (1363165149/2500000000 : ℝ)] ![(10093514746709/100000000000000 : ℝ), (21291739877511/50000000000000 : ℝ), (739421960677/1562500000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1558335567/10000000000 : ℝ)|^5407 ≤ (10093514746709/100000000000000 : ℝ)^4383
        have hw : |(-1558335567/10000000000 : ℝ)|=(1558335567/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5005609783/10000000000 : ℝ)|^5407 ≤ (21291739877511/50000000000000 : ℝ)^4383
        have hw : |(5005609783/10000000000 : ℝ)|=(5005609783/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1363165149/2500000000 : ℝ)|^5407 ≤ (739421960677/1562500000000 : ℝ)^4383
        have hw : |(1363165149/2500000000 : ℝ)|=(1363165149/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1723_box_9 (p : ℝ) (hpa : (5399/1024 : ℝ) ≤ p) (hpb : p ≤ (5407/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5196146983/10000000000 : ℝ)*x 0 + (-260364389/2000000000 : ℝ)*x 1 + (545266077/1000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5196146983/10000000000 : ℝ)^5407 ≤ (222959561961/500000000000 : ℝ)^4383 := by
    have hnat : (5196146983 : ℕ)^5407*500000000000^4383 ≤ 222959561961^4383*10000000000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5196146983 10000000000 222959561961 500000000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (260364389/2000000000 : ℝ)^5407 ≤ (4042540119789/50000000000000 : ℝ)^4383 := by
    have hnat : (260364389 : ℕ)^5407*50000000000000^4383 ≤ 4042540119789^4383*2000000000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      260364389 2000000000 4042540119789 50000000000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (545266077/1000000000 : ℝ)^5407 ≤ (5915375918283/12500000000000 : ℝ)^4383 := by
    have hnat : (545266077 : ℕ)^5407*12500000000000^4383 ≤ 5915375918283^4383*1000000000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      545266077 1000000000 5915375918283 12500000000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (5407/1024 : ℝ)) 5407 4383 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5196146983/10000000000 : ℝ), (-260364389/2000000000 : ℝ), (545266077/1000000000 : ℝ)] ![(222959561961/500000000000 : ℝ), (4042540119789/50000000000000 : ℝ), (5915375918283/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5196146983/10000000000 : ℝ)|^5407 ≤ (222959561961/500000000000 : ℝ)^4383
        have hw : |(5196146983/10000000000 : ℝ)|=(5196146983/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-260364389/2000000000 : ℝ)|^5407 ≤ (4042540119789/50000000000000 : ℝ)^4383
        have hw : |(-260364389/2000000000 : ℝ)|=(260364389/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(545266077/1000000000 : ℝ)|^5407 ≤ (5915375918283/12500000000000 : ℝ)^4383
        have hw : |(545266077/1000000000 : ℝ)|=(545266077/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1723_box_10 (p : ℝ) (hpa : (5399/1024 : ℝ) ≤ p) (hpb : p ≤ (5407/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5196146877/10000000000 : ℝ)*x 0 + (340791301/625000000 : ℝ)*x 1 + (-325455507/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5196146877/10000000000 : ℝ)^5407 ≤ (44591911270013/100000000000000 : ℝ)^4383 := by
    have hnat : (5196146877 : ℕ)^5407*100000000000000^4383 ≤ 44591911270013^4383*10000000000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5196146877 10000000000 44591911270013 100000000000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (340791301/625000000 : ℝ)^5407 ≤ (11830751959691/25000000000000 : ℝ)^4383 := by
    have hnat : (340791301 : ℕ)^5407*25000000000000^4383 ≤ 11830751959691^4383*625000000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      340791301 625000000 11830751959691 25000000000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (325455507/2500000000 : ℝ)^5407 ≤ (252658777359/3125000000000 : ℝ)^4383 := by
    have hnat : (325455507 : ℕ)^5407*3125000000000^4383 ≤ 252658777359^4383*2500000000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      325455507 2500000000 252658777359 3125000000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (5407/1024 : ℝ)) 5407 4383 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5196146877/10000000000 : ℝ), (340791301/625000000 : ℝ), (-325455507/2500000000 : ℝ)] ![(44591911270013/100000000000000 : ℝ), (11830751959691/25000000000000 : ℝ), (252658777359/3125000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5196146877/10000000000 : ℝ)|^5407 ≤ (44591911270013/100000000000000 : ℝ)^4383
        have hw : |(5196146877/10000000000 : ℝ)|=(5196146877/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(340791301/625000000 : ℝ)|^5407 ≤ (11830751959691/25000000000000 : ℝ)^4383
        have hw : |(340791301/625000000 : ℝ)|=(340791301/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-325455507/2500000000 : ℝ)|^5407 ≤ (252658777359/3125000000000 : ℝ)^4383
        have hw : |(-325455507/2500000000 : ℝ)|=(325455507/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1723_box_11 (p : ℝ) (hpa : (5399/1024 : ℝ) ≤ p) (hpb : p ≤ (5407/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (4605086869/10000000000 : ℝ)*x 0 + (1924267433/5000000000 : ℝ)*x 1 + (481066777/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4605086869/10000000000 : ℝ)^5407 ≤ (19210121299353/50000000000000 : ℝ)^4383 := by
    have hnat : (4605086869 : ℕ)^5407*50000000000000^4383 ≤ 19210121299353^4383*10000000000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4605086869 10000000000 19210121299353 50000000000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1924267433/5000000000 : ℝ)^5407 ≤ (6157976380201/20000000000000 : ℝ)^4383 := by
    have hnat : (1924267433 : ℕ)^5407*20000000000000^4383 ≤ 6157976380201^4383*5000000000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1924267433 5000000000 6157976380201 20000000000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (481066777/1250000000 : ℝ)^5407 ≤ (6157975097159/20000000000000 : ℝ)^4383 := by
    have hnat : (481066777 : ℕ)^5407*20000000000000^4383 ≤ 6157975097159^4383*1250000000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      481066777 1250000000 6157975097159 20000000000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (5407/1024 : ℝ)) 5407 4383 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4605086869/10000000000 : ℝ), (1924267433/5000000000 : ℝ), (481066777/1250000000 : ℝ)] ![(19210121299353/50000000000000 : ℝ), (6157976380201/20000000000000 : ℝ), (6157975097159/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4605086869/10000000000 : ℝ)|^5407 ≤ (19210121299353/50000000000000 : ℝ)^4383
        have hw : |(4605086869/10000000000 : ℝ)|=(4605086869/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1924267433/5000000000 : ℝ)|^5407 ≤ (6157976380201/20000000000000 : ℝ)^4383
        have hw : |(1924267433/5000000000 : ℝ)|=(1924267433/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(481066777/1250000000 : ℝ)|^5407 ≤ (6157975097159/20000000000000 : ℝ)^4383
        have hw : |(481066777/1250000000 : ℝ)|=(481066777/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1723_box_12 (p : ℝ) (hpa : (5399/1024 : ℝ) ≤ p) (hpb : p ≤ (5407/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-1189204289/10000000000 : ℝ)*x 0 + (5574807799/10000000000 : ℝ)*x 1 + (2576456159/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1189204289/10000000000 : ℝ)^5407 ≤ (903896509703/12500000000000 : ℝ)^4383 := by
    have hnat : (1189204289 : ℕ)^5407*12500000000000^4383 ≤ 903896509703^4383*10000000000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1189204289 10000000000 903896509703 12500000000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5574807799/10000000000 : ℝ)^5407 ≤ (6079272628701/12500000000000 : ℝ)^4383 := by
    have hnat : (5574807799 : ℕ)^5407*12500000000000^4383 ≤ 6079272628701^4383*10000000000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5574807799 10000000000 6079272628701 12500000000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2576456159/5000000000 : ℝ)^5407 ≤ (44134646883977/100000000000000 : ℝ)^4383 := by
    have hnat : (2576456159 : ℕ)^5407*100000000000000^4383 ≤ 44134646883977^4383*5000000000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2576456159 5000000000 44134646883977 100000000000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (5407/1024 : ℝ)) 5407 4383 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1189204289/10000000000 : ℝ), (5574807799/10000000000 : ℝ), (2576456159/5000000000 : ℝ)] ![(903896509703/12500000000000 : ℝ), (6079272628701/12500000000000 : ℝ), (44134646883977/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1189204289/10000000000 : ℝ)|^5407 ≤ (903896509703/12500000000000 : ℝ)^4383
        have hw : |(-1189204289/10000000000 : ℝ)|=(1189204289/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5574807799/10000000000 : ℝ)|^5407 ≤ (6079272628701/12500000000000 : ℝ)^4383
        have hw : |(5574807799/10000000000 : ℝ)|=(5574807799/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2576456159/5000000000 : ℝ)|^5407 ≤ (44134646883977/100000000000000 : ℝ)^4383
        have hw : |(2576456159/5000000000 : ℝ)|=(2576456159/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1723_box_13 (p : ℝ) (hpa : (5399/1024 : ℝ) ≤ p) (hpb : p ≤ (5407/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (2699408001/5000000000 : ℝ)*x 0 + (-717554031/5000000000 : ℝ)*x 1 + (128822811/250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2699408001/5000000000 : ℝ)^5407 ≤ (23373591695399/50000000000000 : ℝ)^4383 := by
    have hnat : (2699408001 : ℕ)^5407*50000000000000^4383 ≤ 23373591695399^4383*5000000000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2699408001 5000000000 23373591695399 50000000000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (717554031/5000000000 : ℝ)^5407 ≤ (9118168426857/100000000000000 : ℝ)^4383 := by
    have hnat : (717554031 : ℕ)^5407*100000000000000^4383 ≤ 9118168426857^4383*5000000000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      717554031 5000000000 9118168426857 100000000000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (128822811/250000000 : ℝ)^5407 ≤ (44134648173033/100000000000000 : ℝ)^4383 := by
    have hnat : (128822811 : ℕ)^5407*100000000000000^4383 ≤ 44134648173033^4383*250000000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      128822811 250000000 44134648173033 100000000000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (5407/1024 : ℝ)) 5407 4383 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2699408001/5000000000 : ℝ), (-717554031/5000000000 : ℝ), (128822811/250000000 : ℝ)] ![(23373591695399/50000000000000 : ℝ), (9118168426857/100000000000000 : ℝ), (44134648173033/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2699408001/5000000000 : ℝ)|^5407 ≤ (23373591695399/50000000000000 : ℝ)^4383
        have hw : |(2699408001/5000000000 : ℝ)|=(2699408001/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-717554031/5000000000 : ℝ)|^5407 ≤ (9118168426857/100000000000000 : ℝ)^4383
        have hw : |(-717554031/5000000000 : ℝ)|=(717554031/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(128822811/250000000 : ℝ)|^5407 ≤ (44134648173033/100000000000000 : ℝ)^4383
        have hw : |(128822811/250000000 : ℝ)|=(128822811/250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1723_box_14 (p : ℝ) (hpa : (5399/1024 : ℝ) ≤ p) (hpb : p ≤ (5407/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (1079763221/2000000000 : ℝ)*x 0 + (5152912329/10000000000 : ℝ)*x 1 + (-1435108071/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1079763221/2000000000 : ℝ)^5407 ≤ (46747184491017/100000000000000 : ℝ)^4383 := by
    have hnat : (1079763221 : ℕ)^5407*100000000000000^4383 ≤ 46747184491017^4383*2000000000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1079763221 2000000000 46747184491017 100000000000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5152912329/10000000000 : ℝ)^5407 ≤ (44134647000203/100000000000000 : ℝ)^4383 := by
    have hnat : (5152912329 : ℕ)^5407*100000000000000^4383 ≤ 44134647000203^4383*10000000000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5152912329 10000000000 44134647000203 100000000000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1435108071/10000000000 : ℝ)^5407 ≤ (9118168497399/100000000000000 : ℝ)^4383 := by
    have hnat : (1435108071 : ℕ)^5407*100000000000000^4383 ≤ 9118168497399^4383*10000000000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1435108071 10000000000 9118168497399 100000000000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (5407/1024 : ℝ)) 5407 4383 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1079763221/2000000000 : ℝ), (5152912329/10000000000 : ℝ), (-1435108071/10000000000 : ℝ)] ![(46747184491017/100000000000000 : ℝ), (44134647000203/100000000000000 : ℝ), (9118168497399/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1079763221/2000000000 : ℝ)|^5407 ≤ (46747184491017/100000000000000 : ℝ)^4383
        have hw : |(1079763221/2000000000 : ℝ)|=(1079763221/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5152912329/10000000000 : ℝ)|^5407 ≤ (44134647000203/100000000000000 : ℝ)^4383
        have hw : |(5152912329/10000000000 : ℝ)|=(5152912329/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1435108071/10000000000 : ℝ)|^5407 ≤ (9118168497399/100000000000000 : ℝ)^4383
        have hw : |(-1435108071/10000000000 : ℝ)|=(1435108071/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1723_box_15 (p : ℝ) (hpa : (5399/1024 : ℝ) ≤ p) (hpb : p ≤ (5407/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (225312969/625000000 : ℝ)*x 0 + (4348592409/10000000000 : ℝ)*x 1 + (4348592011/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (225312969/625000000 : ℝ)^5407 ≤ (28404437390927/100000000000000 : ℝ)^4383 := by
    have hnat : (225312969 : ℕ)^5407*100000000000000^4383 ≤ 28404437390927^4383*625000000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      225312969 625000000 28404437390927 100000000000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4348592409/10000000000 : ℝ)^5407 ≤ (1118680728587/3125000000000 : ℝ)^4383 := by
    have hnat : (4348592409 : ℕ)^5407*3125000000000^4383 ≤ 1118680728587^4383*10000000000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4348592409 10000000000 1118680728587 3125000000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4348592011/10000000000 : ℝ)^5407 ≤ (35797779272979/100000000000000 : ℝ)^4383 := by
    have hnat : (4348592011 : ℕ)^5407*100000000000000^4383 ≤ 35797779272979^4383*10000000000^5407 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4348592011 10000000000 35797779272979 100000000000000 5407 4383 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (5407/1024 : ℝ)) 5407 4383 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(225312969/625000000 : ℝ), (4348592409/10000000000 : ℝ), (4348592011/10000000000 : ℝ)] ![(28404437390927/100000000000000 : ℝ), (1118680728587/3125000000000 : ℝ), (35797779272979/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(225312969/625000000 : ℝ)|^5407 ≤ (28404437390927/100000000000000 : ℝ)^4383
        have hw : |(225312969/625000000 : ℝ)|=(225312969/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4348592409/10000000000 : ℝ)|^5407 ≤ (1118680728587/3125000000000 : ℝ)^4383
        have hw : |(4348592409/10000000000 : ℝ)|=(4348592409/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4348592011/10000000000 : ℝ)|^5407 ≤ (35797779272979/100000000000000 : ℝ)^4383
        have hw : |(4348592011/10000000000 : ℝ)|=(4348592011/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1723_box (p A d : ℝ) (hA : A ≤ 3) (hpa : (5399/1024 : ℝ) ≤ p) (hpb : p ≤ (5407/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (199267911/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (16999/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (2527/25000 : ℝ)*pair X i i ≤ pair X i h) :
    -(8359/12500 : ℝ) ≤ X 0 0 ∧ X 0 0 ≤ -(29353/50000 : ℝ) ∧ (81893/100000 : ℝ) ≤ X 0 1 ∧ X 0 1 ≤ (18121/20000 : ℝ) := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (16999/100000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (2527/25000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (16999/100000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (2527/25000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (16999/100000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (2527/25000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (16999/100000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (2527/25000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (16999/100000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (2527/25000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (16999/100000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (2527/25000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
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
  have hpowlo : (2527/25000 : ℝ) ^ (5399/1024 : ℝ) ≤ (141278583286191/25000000000000000000 : ℝ) := by
    have hpowers : (2527/25000 : ℝ)^5399 ≤ (141278583286191/25000000000000000000 : ℝ)^1024 := by
      have hnat : (2527 : ℕ)^5399*25000000000000000000^1024 ≤ 141278583286191^1024*25000^5399 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2527 25000 141278583286191 25000000000000000000 5399 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (2527/25000 : ℝ)) (X := (141278583286191/25000000000000000000 : ℝ)) (by norm_num) (by norm_num) 5399 1024 (by norm_num) hpowers
    exact h
  have hpowhi : (16999/100000 : ℝ) ^ (5399/1024 : ℝ) ≤ (1751730517780119/20000000000000000000 : ℝ) := by
    have hpowers : (16999/100000 : ℝ)^5399 ≤ (1751730517780119/20000000000000000000 : ℝ)^1024 := by
      have hnat : (16999 : ℕ)^5399*20000000000000000000^1024 ≤ 1751730517780119^1024*100000^5399 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        16999 100000 1751730517780119 20000000000000000000 5399 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (16999/100000 : ℝ)) (X := (1751730517780119/20000000000000000000 : ℝ)) (by norm_num) (by norm_num) 5399 1024 (by norm_num) hpowers
    exact h
  have hcorner00 : (12500141278583286191/12500000000000000000 : ℝ) ≤ (10000021436355889/10000000000000000 : ℝ) ^ (5399/1024 : ℝ) := by
    have hpowers : (12500141278583286191/12500000000000000000 : ℝ)^1024 ≤ (10000021436355889/10000000000000000 : ℝ)^5399 := by
      have hnat : (12500141278583286191 : ℕ)^1024*10000000000000000^5399 ≤ 10000021436355889^5399*12500000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        12500141278583286191 12500000000000000000 10000021436355889 10000000000000000 1024 5399 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10000021436355889/10000000000000000 : ℝ)) (X := (12500141278583286191/12500000000000000000 : ℝ)) (by norm_num) 5399 1024 (by norm_num) hpowers
    exact h
  have hcorner10 : (100009323766922045359/100000000000000000000 : ℝ) ≤ (1000017683231473/1000000000000000 : ℝ) ^ (5399/1024 : ℝ) := by
    have hpowers : (100009323766922045359/100000000000000000000 : ℝ)^1024 ≤ (1000017683231473/1000000000000000 : ℝ)^5399 := by
      have hnat : (100009323766922045359 : ℕ)^1024*1000000000000000^5399 ≤ 1000017683231473^5399*100000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        100009323766922045359 100000000000000000000 1000017683231473 1000000000000000 1024 5399 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (1000017683231473/1000000000000000 : ℝ)) (X := (100009323766922045359/100000000000000000000 : ℝ)) (by norm_num) 5399 1024 (by norm_num) hpowers
    exact h
  have hcorner11 : (10001751730517780119/10000000000000000000 : ℝ) ≤ (10000332228273571/10000000000000000 : ℝ) ^ (5399/1024 : ℝ) := by
    have hpowers : (10001751730517780119/10000000000000000000 : ℝ)^1024 ≤ (10000332228273571/10000000000000000 : ℝ)^5399 := by
      have hnat : (10001751730517780119 : ℕ)^1024*10000000000000000^5399 ≤ 10000332228273571^5399*10000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        10001751730517780119 10000000000000000000 10000332228273571 10000000000000000 1024 5399 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10000332228273571/10000000000000000 : ℝ)) (X := (10001751730517780119/10000000000000000000 : ℝ)) (by norm_num) 5399 1024 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(141278583286191/25000000000000000000 : ℝ) ≤ ((22969002077741500481/22970000000000000000 : ℝ)+2*(51798652947/229700000000000 : ℝ)*(2527/25000 : ℝ))^(5399/1024 : ℝ) := by
    rw [show (22969002077741500481/22970000000000000000 : ℝ)+2*(51798652947/229700000000000 : ℝ)*(2527/25000 : ℝ)=(10000021436355889/10000000000000000 : ℝ) by norm_num, show 1+2*(141278583286191/25000000000000000000 : ℝ)=(12500141278583286191/12500000000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(1751730517780119/20000000000000000000 : ℝ)+(141278583286191/25000000000000000000 : ℝ) ≤ ((22969002077741500481/22970000000000000000 : ℝ)+(51798652947/229700000000000 : ℝ)*((16999/100000 : ℝ)+(2527/25000 : ℝ)))^(5399/1024 : ℝ) := by
    rw [show (22969002077741500481/22970000000000000000 : ℝ)+(51798652947/229700000000000 : ℝ)*((16999/100000 : ℝ)+(2527/25000 : ℝ))=(1000017683231473/1000000000000000 : ℝ) by norm_num, show 1+(1751730517780119/20000000000000000000 : ℝ)+(141278583286191/25000000000000000000 : ℝ)=(100009323766922045359/100000000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(1751730517780119/20000000000000000000 : ℝ) ≤ ((22969002077741500481/22970000000000000000 : ℝ)+2*(51798652947/229700000000000 : ℝ)*(16999/100000 : ℝ))^(5399/1024 : ℝ) := by
    rw [show (22969002077741500481/22970000000000000000 : ℝ)+2*(51798652947/229700000000000 : ℝ)*(16999/100000 : ℝ)=(10000332228273571/10000000000000000 : ℝ) by norm_num, show 1+2*(1751730517780119/20000000000000000000 : ℝ)=(10001751730517780119/10000000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (22969002077741500481/22970000000000000000 : ℝ)*(X 1 0+X 2 0)+(51798652947/229700000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (5399/1024 : ℝ)) (lo := (2527/25000 : ℝ)) (hi := (16999/100000 : ℝ)) (c := (22969002077741500481/22970000000000000000 : ℝ)) (alpha := (51798652947/229700000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (22969002077741500481/22970000000000000000 : ℝ)*(X 0 1+X 2 1)+(51798652947/229700000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (5399/1024 : ℝ)) (lo := (2527/25000 : ℝ)) (hi := (16999/100000 : ℝ)) (c := (22969002077741500481/22970000000000000000 : ℝ)) (alpha := (51798652947/229700000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (22969002077741500481/22970000000000000000 : ℝ)*(X 0 2+X 1 2)+(51798652947/229700000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (5399/1024 : ℝ)) (lo := (2527/25000 : ℝ)) (hi := (16999/100000 : ℝ)) (c := (22969002077741500481/22970000000000000000 : ℝ)) (alpha := (51798652947/229700000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-5287929/50000000 : ℝ)*X 0 0+(5410451619/10000000000 : ℝ)*X 0 1+(2705225251/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1723_box_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((1044932303/2000000000 : ℝ)*X 1 0+(-1321293281/10000000000 : ℝ)*X 1 1+(270522563/500000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1723_box_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((6530827/12500000 : ℝ)*X 2 0+(541045083/1000000000 : ℝ)*X 2 1+(-660646881/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1723_box_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((2234469489/5000000000 : ℝ)*X 0 0+(3919126553/10000000000 : ℝ)*X 0 1+(1959562597/5000000000 : ℝ)*X 0 2+(2234469489/5000000000 : ℝ)*X 1 0+(3919126553/10000000000 : ℝ)*X 1 1+(1959562597/5000000000 : ℝ)*X 1 2+(2234469489/5000000000 : ℝ)*X 2 0+(3919126553/10000000000 : ℝ)*X 2 1+(1959562597/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1723_box_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-211970007/1250000000 : ℝ)*X 0 0+(5177886533/10000000000 : ℝ)*X 0 1+(5177886431/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1723_box_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((1345474647/2500000000 : ℝ)*X 1 0+(-712230247/5000000000 : ℝ)*X 1 1+(5177886401/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1723_box_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((538189853/1000000000 : ℝ)*X 2 0+(2588943249/5000000000 : ℝ)*X 2 1+(-1424460443/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1723_box_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((1845738851/5000000000 : ℝ)*X 0 0+(861409719/2000000000 : ℝ)*X 0 1+(2153524423/5000000000 : ℝ)*X 0 2+(1845738851/5000000000 : ℝ)*X 1 0+(861409719/2000000000 : ℝ)*X 1 1+(2153524423/5000000000 : ℝ)*X 1 2+(1845738851/5000000000 : ℝ)*X 2 0+(861409719/2000000000 : ℝ)*X 2 1+(2153524423/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1723_box_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp8 : ((-1558335567/10000000000 : ℝ)*X 0 0+(5005609783/10000000000 : ℝ)*X 0 1+(1363165149/2500000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1723_box_8 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp9 : ((5196146983/10000000000 : ℝ)*X 1 0+(-260364389/2000000000 : ℝ)*X 1 1+(545266077/1000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1723_box_9 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp10 : ((5196146877/10000000000 : ℝ)*X 2 0+(340791301/625000000 : ℝ)*X 2 1+(-325455507/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1723_box_10 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp11 : ((4605086869/10000000000 : ℝ)*X 0 0+(1924267433/5000000000 : ℝ)*X 0 1+(481066777/1250000000 : ℝ)*X 0 2+(4605086869/10000000000 : ℝ)*X 1 0+(1924267433/5000000000 : ℝ)*X 1 1+(481066777/1250000000 : ℝ)*X 1 2+(4605086869/10000000000 : ℝ)*X 2 0+(1924267433/5000000000 : ℝ)*X 2 1+(481066777/1250000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1723_box_11 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp12 : ((-1189204289/10000000000 : ℝ)*X 0 0+(5574807799/10000000000 : ℝ)*X 0 1+(2576456159/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1723_box_12 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp13 : ((2699408001/5000000000 : ℝ)*X 1 0+(-717554031/5000000000 : ℝ)*X 1 1+(128822811/250000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1723_box_13 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp14 : ((1079763221/2000000000 : ℝ)*X 2 0+(5152912329/10000000000 : ℝ)*X 2 1+(-1435108071/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1723_box_14 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp15 : ((225312969/625000000 : ℝ)*X 0 0+(4348592409/10000000000 : ℝ)*X 0 1+(4348592011/10000000000 : ℝ)*X 0 2+(225312969/625000000 : ℝ)*X 1 0+(4348592409/10000000000 : ℝ)*X 1 1+(4348592011/10000000000 : ℝ)*X 1 2+(225312969/625000000 : ℝ)*X 2 0+(4348592409/10000000000 : ℝ)*X 2 1+(4348592011/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1723_box_15 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  refine ⟨?_,?_,?_,?_⟩
  ·
    have hcertificate_margin : (-8359/12500 : ℝ) ≤ (-19199998246599664209424852216143/28712500000000000000000000000000 : ℝ) := by norm_num
    linear_combination (812151/50000000000000 : ℝ)*(lower1) + (93567/390625000000 : ℝ)*(lower3) + (2011791/25000000000000 : ℝ)*(lower4) + (34735755208467/2500000000000 : ℝ)*(major0) + (34735755208467/2500000000000 : ℝ)*(major1) + (34735755208467/2500000000000 : ℝ)*(major2) + (91430677/100000000000000 : ℝ)*(sp1) + (19219519/50000000000000 : ℝ)*(sp3) + (105194114227631/5000000000000 : ℝ)*(sp4) + (131492678339371/6250000000000 : ℝ)*(sp5) + (2103881338408331/100000000000000 : ℝ)*(sp6) + (2178960546083/312500000000 : ℝ)*(sp7) + (82538499/12500000000000 : ℝ)*(sp8) + (803226141/50000000000000 : ℝ)*(sp14) + (348633706592799/50000000000000 : ℝ)*(f.failure) + (525970736215153/25000000000000 : ℝ)*(f.sum) + (1428135405427/574250000000000000000000000 : ℝ)*base66 + (455092500541422627/57425000000000000000000000000000 : ℝ)*base67 + (582463207849472627/57425000000000000000000000000000 : ℝ)*base69 + (59948612181197627/57425000000000000000000000000000 : ℝ)*base71 + (263794142871/2297000000000000000000000000 : ℝ)*base73 + (456574922437272627/57425000000000000000000000000000 : ℝ)*base75 + (163507190879972627/57425000000000000000000000000000 : ℝ)*base77 + (99778332447922627/57425000000000000000000000000000 : ℝ)*base79 + (12705850944323/2297000000000000000000000000 : ℝ)*base81 + (1/100000000000000 : ℝ)*base85 + (1/100000000000000 : ℝ)*base87 + (15627111/5000000000000000000000 : ℝ)*base90 + (15627111/5000000000000000000000 : ℝ)*base92 + (15627111/5000000000000000000000 : ℝ)*base94 + hcertificate_margin
  ·
    have hcertificate_margin : (29353/50000 : ℝ) ≤ (42141559396491098270617717448523/71781250000000000000000000000000 : ℝ) := by norm_num
    linear_combination (569197/500000000000 : ℝ)*(upper3) + (4898453/100000000000000 : ℝ)*(upper4) + (86140217/100000000000000 : ℝ)*(lower5) + (93626395767311/6250000000000 : ℝ)*(major0) + (93626395767311/6250000000000 : ℝ)*(major1) + (93626395767311/6250000000000 : ℝ)*(major2) + (1112354756443189/50000000000000 : ℝ)*(sp0) + (2224710419681733/100000000000000 : ℝ)*(sp1) + (222471131079391/10000000000000 : ℝ)*(sp2) + (751761579301037/100000000000000 : ℝ)*(sp3) + (927417107/50000000000000 : ℝ)*(sp5) + (963722037/100000000000000 : ℝ)*(sp6) + (1373780243/100000000000000 : ℝ)*(sp7) + (2761629569/100000000000000 : ℝ)*(sp8) + (2349259228379/312500000000 : ℝ)*(f.failure) + (2224712274515947/100000000000000 : ℝ)*(f.sum) + (32203041266007/11485000000000000000000000000 : ℝ)*base65 + (664012665592410909/143562500000000000000000000000000 : ℝ)*base68 + (221791348466526591/143562500000000000000000000000000 : ℝ)*base69 + (558939773747089091/143562500000000000000000000000000 : ℝ)*base71 + (12763232961873/11485000000000000000000000000 : ℝ)*base74 + (199583613074598409/143562500000000000000000000000000 : ℝ)*base76 + (172578104506098409/143562500000000000000000000000000 : ℝ)*base78 + (477981825120473409/143562500000000000000000000000000 : ℝ)*base80 + (21942856839947/11485000000000000000000000000 : ℝ)*base81 + (246269/31250000000000000000 : ℝ)*base89 + (246269/31250000000000000000 : ℝ)*base91 + (246269/31250000000000000000 : ℝ)*base93 + hcertificate_margin
  ·
    have hcertificate_margin : (81893/100000 : ℝ) ≤ (2351431678194027660101435361/2871250000000000000000000000 : ℝ) := by norm_num
    linear_combination (1098233/20000000000000 : ℝ)*(upper0) + (36888051/100000000000000 : ℝ)*(upper1) + (694941/6250000000000 : ℝ)*(upper2) + (22532937/50000000000000 : ℝ)*(upper3) + (1511304557263223/100000000000000 : ℝ)*(major0) + (1511304557263223/100000000000000 : ℝ)*(major1) + (1511304557263223/100000000000000 : ℝ)*(major2) + (7283648807/100000000000000 : ℝ)*(sp1) + (11699527133/100000000000000 : ℝ)*(sp2) + (245796179/100000000000000 : ℝ)*(sp3) + (2236882067388557/100000000000000 : ℝ)*(sp8) + (2236874783739751/100000000000000 : ℝ)*(sp9) + (139804397991339/6250000000000 : ℝ)*(sp10) + (18960705462887/2500000000000 : ℝ)*(sp11) + (758428464311659/100000000000000 : ℝ)*(f.failure) + (2236882067388557/100000000000000 : ℝ)*(f.sum) + (2762598575437/5742500000000000000000000000 : ℝ)*base66 + (7549327233710210263/2297000000000000000000000000000000 : ℝ)*base67 + (3808254832450210263/2297000000000000000000000000000000 : ℝ)*base69 + (912272293223789737/2297000000000000000000000000000000 : ℝ)*base72 + (4241853427811/2871250000000000000000000000 : ℝ)*base74 + (14619921793595789737/2297000000000000000000000000000000 : ℝ)*base76 + (12628125089206210263/2297000000000000000000000000000000 : ℝ)*base77 + (556048987460789737/2297000000000000000000000000000000 : ℝ)*base80 + (92814812915999/11485000000000000000000000000 : ℝ)*base82 + (1/100000000000000 : ℝ)*base85 + (41874349/10000000000000000000000 : ℝ)*base89 + (41874349/10000000000000000000000 : ℝ)*base91 + (41874349/10000000000000000000000 : ℝ)*base93 + hcertificate_margin
  ·
    have hcertificate_margin : (-18121/20000 : ℝ) ≤ (-1040570235593689900666361867313267/1148500000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (7393117/100000000000000 : ℝ)*(lower0) + (4282607/20000000000000 : ℝ)*(lower2) + (24048593/100000000000000 : ℝ)*(upper3) + (1561949617005969/100000000000000 : ℝ)*(major0) + (1561949617005969/100000000000000 : ℝ)*(major1) + (1561949617005969/100000000000000 : ℝ)*(major2) + (3973467/10000000000000 : ℝ)*(sp0) + (670979731/20000000000000 : ℝ)*(sp5) + (1282131611/25000000000000 : ℝ)*(sp6) + (203899797/50000000000000 : ℝ)*(sp8) + (592563902135639/25000000000000 : ℝ)*(sp12) + (1185126350589083/50000000000000 : ℝ)*(sp13) + (2370250927550377/100000000000000 : ℝ)*(sp14) + (156768805290077/20000000000000 : ℝ)*(sp15) + (156768805290077/20000000000000 : ℝ)*(f.failure) + (2370256056076821/100000000000000 : ℝ)*(f.sum) + (51489231667987/11485000000000000000000000000 : ℝ)*base66 + (9397588046180671089/2297000000000000000000000000000000 : ℝ)*base67 + (6599840056978671089/2297000000000000000000000000000000 : ℝ)*base69 + (2354598927206328911/2297000000000000000000000000000000 : ℝ)*base72 + (248848807453/2871250000000000000000000000 : ℝ)*base74 + (3524229359647671089/2297000000000000000000000000000000 : ℝ)*base75 + (8085010810807328911/2297000000000000000000000000000000 : ℝ)*base78 + (1676226981687671089/2297000000000000000000000000000000 : ℝ)*base79 + (37399505081717/11485000000000000000000000000 : ℝ)*base82 + (1/100000000000000 : ℝ)*base84 + (12819147/2000000000000000000000 : ℝ)*base89 + (12819147/2000000000000000000000 : ℝ)*base91 + (12819147/2000000000000000000000 : ℝ)*base93 + hcertificate_margin
theorem rectangle_w1723_box (p A d : ℝ) (hA : A ≤ 3) (hpa : (5399/1024 : ℝ) ≤ p) (hpb : p ≤ (5407/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (199267911/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (16999/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (2527/25000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(8359/12500 : ℝ) ≤ X j i ∧ X j i ≤ -(29353/50000 : ℝ) else (81893/100000 : ℝ) ≤ X j i ∧ X j i ≤ (18121/20000 : ℝ) := by
  exact frame_box_of_interval_base (base_rectangle_w1723_box p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
theorem rectangle_block_w1723_b1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (5399/1024 : ℝ) ≤ p) (hpb : p ≤ (5407/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (199267911/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (17007/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (10101/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(8359/12500 : ℝ) ≤ X j i ∧ X j i ≤ -(29353/50000 : ℝ) else (81893/100000 : ℝ) ≤ X j i ∧ X j i ≤ (18121/20000 : ℝ) := by
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have h0 := rectangle_w1723_s3 p A d hA hpa hpb X hX hsign hratio hlower
  have h1 := rectangle_w1723_box p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h0 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h0 i h hih).1; nlinarith only [hh,hmain i])
  exact h1
end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem solution (p A d : ℝ) (hA : A ≤ 3) (hpa : (5399/1024 : ℝ) ≤ p) (hpb : p ≤ (5407/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (199267911/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (17007/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (10101/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(8359/12500 : ℝ) ≤ X j i ∧ X j i ≤ -(29353/50000 : ℝ) else (81893/100000 : ℝ) ≤ X j i ∧ X j i ≤ (18121/20000 : ℝ) := by
  exact HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1723_b1 p A d hA hpa hpb X hX hsign hratio hlower

#print axioms solution
