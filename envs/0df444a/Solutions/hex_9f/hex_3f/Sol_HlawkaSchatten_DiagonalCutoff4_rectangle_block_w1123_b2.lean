-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1123_b2
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T15:10:23.984843+00:00
-- url     : https://prove2.me/submissions/f4dd02d3-7067-4215-a6c3-137f853c1b30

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
theorem support_rectangle_w1123_s6_0 (p : ℝ) (hpa : (8315/2048 : ℝ) ≤ p) (hpb : p ≤ (2079/512 : ℝ)) (x : Fin 3 → ℝ) :
    (-135998231/625000000 : ℝ)*x 0 + (1078752431/2000000000 : ℝ)*x 1 + (5265062843/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (135998231/625000000 : ℝ)^2079 ≤ (13220221452313/100000000000000 : ℝ)^1567 := by
    have hnat : (135998231 : ℕ)^2079*100000000000000^1567 ≤ 13220221452313^1567*625000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      135998231 625000000 13220221452313 100000000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1078752431/2000000000 : ℝ)^2079 ≤ (44084953406983/100000000000000 : ℝ)^1567 := by
    have hnat : (1078752431 : ℕ)^2079*100000000000000^1567 ≤ 44084953406983^1567*2000000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1078752431 2000000000 44084953406983 100000000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5265062843/10000000000 : ℝ)^2079 ≤ (21347412563429/50000000000000 : ℝ)^1567 := by
    have hnat : (5265062843 : ℕ)^2079*50000000000000^1567 ≤ 21347412563429^1567*10000000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5265062843 10000000000 21347412563429 50000000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2079/512 : ℝ)) 2079 1567 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-135998231/625000000 : ℝ), (1078752431/2000000000 : ℝ), (5265062843/10000000000 : ℝ)] ![(13220221452313/100000000000000 : ℝ), (44084953406983/100000000000000 : ℝ), (21347412563429/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-135998231/625000000 : ℝ)|^2079 ≤ (13220221452313/100000000000000 : ℝ)^1567
        have hw : |(-135998231/625000000 : ℝ)|=(135998231/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1078752431/2000000000 : ℝ)|^2079 ≤ (44084953406983/100000000000000 : ℝ)^1567
        have hw : |(1078752431/2000000000 : ℝ)|=(1078752431/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5265062843/10000000000 : ℝ)|^2079 ≤ (21347412563429/50000000000000 : ℝ)^1567
        have hw : |(5265062843/10000000000 : ℝ)|=(5265062843/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1123_s6_1 (p : ℝ) (hpa : (8315/2048 : ℝ) ≤ p) (hpb : p ≤ (2079/512 : ℝ)) (x : Fin 3 → ℝ) :
    (53449217/100000000 : ℝ)*x 0 + (-448252109/2000000000 : ℝ)*x 1 + (1316265711/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (53449217/100000000 : ℝ)^2079 ≤ (43556119193403/100000000000000 : ℝ)^1567 := by
    have hnat : (53449217 : ℕ)^2079*100000000000000^1567 ≤ 43556119193403^1567*100000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      53449217 100000000 43556119193403 100000000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (448252109/2000000000 : ℝ)^2079 ≤ (13749055653337/100000000000000 : ℝ)^1567 := by
    have hnat : (448252109 : ℕ)^2079*100000000000000^1567 ≤ 13749055653337^1567*2000000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      448252109 2000000000 13749055653337 100000000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1316265711/2500000000 : ℝ)^2079 ≤ (2668426571101/6250000000000 : ℝ)^1567 := by
    have hnat : (1316265711 : ℕ)^2079*6250000000000^1567 ≤ 2668426571101^1567*2500000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1316265711 2500000000 2668426571101 6250000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2079/512 : ℝ)) 2079 1567 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(53449217/100000000 : ℝ), (-448252109/2000000000 : ℝ), (1316265711/2500000000 : ℝ)] ![(43556119193403/100000000000000 : ℝ), (13749055653337/100000000000000 : ℝ), (2668426571101/6250000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(53449217/100000000 : ℝ)|^2079 ≤ (43556119193403/100000000000000 : ℝ)^1567
        have hw : |(53449217/100000000 : ℝ)|=(53449217/100000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-448252109/2000000000 : ℝ)|^2079 ≤ (13749055653337/100000000000000 : ℝ)^1567
        have hw : |(-448252109/2000000000 : ℝ)|=(448252109/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1316265711/2500000000 : ℝ)|^2079 ≤ (2668426571101/6250000000000 : ℝ)^1567
        have hw : |(1316265711/2500000000 : ℝ)|=(1316265711/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1123_s6_2 (p : ℝ) (hpa : (8315/2048 : ℝ) ≤ p) (hpb : p ≤ (2079/512 : ℝ)) (x : Fin 3 → ℝ) :
    (5344921689/10000000000 : ℝ)*x 0 + (1053012571/2000000000 : ℝ)*x 1 + (-448252109/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5344921689/10000000000 : ℝ)^2079 ≤ (1742244762979/4000000000000 : ℝ)^1567 := by
    have hnat : (5344921689 : ℕ)^2079*4000000000000^1567 ≤ 1742244762979^1567*10000000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5344921689 10000000000 1742244762979 4000000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1053012571/2000000000 : ℝ)^2079 ≤ (42694825255961/100000000000000 : ℝ)^1567 := by
    have hnat : (1053012571 : ℕ)^2079*100000000000000^1567 ≤ 42694825255961^1567*2000000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1053012571 2000000000 42694825255961 100000000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (448252109/2000000000 : ℝ)^2079 ≤ (13749055653337/100000000000000 : ℝ)^1567 := by
    have hnat : (448252109 : ℕ)^2079*100000000000000^1567 ≤ 13749055653337^1567*2000000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      448252109 2000000000 13749055653337 100000000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2079/512 : ℝ)) 2079 1567 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5344921689/10000000000 : ℝ), (1053012571/2000000000 : ℝ), (-448252109/2000000000 : ℝ)] ![(1742244762979/4000000000000 : ℝ), (42694825255961/100000000000000 : ℝ), (13749055653337/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5344921689/10000000000 : ℝ)|^2079 ≤ (1742244762979/4000000000000 : ℝ)^1567
        have hw : |(5344921689/10000000000 : ℝ)|=(5344921689/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1053012571/2000000000 : ℝ)|^2079 ≤ (42694825255961/100000000000000 : ℝ)^1567
        have hw : |(1053012571/2000000000 : ℝ)|=(1053012571/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-448252109/2000000000 : ℝ)|^2079 ≤ (13749055653337/100000000000000 : ℝ)^1567
        have hw : |(-448252109/2000000000 : ℝ)|=(448252109/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1123_s6_3 (p : ℝ) (hpa : (8315/2048 : ℝ) ≤ p) (hpb : p ≤ (2079/512 : ℝ)) (x : Fin 3 → ℝ) :
    (2183668763/5000000000 : ℝ)*x 0 + (1060413509/2500000000 : ℝ)*x 1 + (4496744103/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2183668763/5000000000 : ℝ)^2079 ≤ (16658333318591/50000000000000 : ℝ)^1567 := by
    have hnat : (2183668763 : ℕ)^2079*50000000000000^1567 ≤ 16658333318591^1567*5000000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2183668763 5000000000 16658333318591 50000000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1060413509/2500000000 : ℝ)^2079 ≤ (2003163975241/6250000000000 : ℝ)^1567 := by
    have hnat : (1060413509 : ℕ)^2079*6250000000000^1567 ≤ 2003163975241^1567*2500000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1060413509 2500000000 2003163975241 6250000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4496744103/10000000000 : ℝ)^2079 ≤ (6926541948733/20000000000000 : ℝ)^1567 := by
    have hnat : (4496744103 : ℕ)^2079*20000000000000^1567 ≤ 6926541948733^1567*10000000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4496744103 10000000000 6926541948733 20000000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2079/512 : ℝ)) 2079 1567 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2183668763/5000000000 : ℝ), (1060413509/2500000000 : ℝ), (4496744103/10000000000 : ℝ)] ![(16658333318591/50000000000000 : ℝ), (2003163975241/6250000000000 : ℝ), (6926541948733/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2183668763/5000000000 : ℝ)|^2079 ≤ (16658333318591/50000000000000 : ℝ)^1567
        have hw : |(2183668763/5000000000 : ℝ)|=(2183668763/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1060413509/2500000000 : ℝ)|^2079 ≤ (2003163975241/6250000000000 : ℝ)^1567
        have hw : |(1060413509/2500000000 : ℝ)|=(1060413509/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4496744103/10000000000 : ℝ)|^2079 ≤ (6926541948733/20000000000000 : ℝ)^1567
        have hw : |(4496744103/10000000000 : ℝ)|=(4496744103/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1123_s6_4 (p : ℝ) (hpa : (8315/2048 : ℝ) ≤ p) (hpb : p ≤ (2079/512 : ℝ)) (x : Fin 3 → ℝ) :
    (-87039071/400000000 : ℝ)*x 0 + (164543369/312500000 : ℝ)*x 1 + (2696717981/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (87039071/400000000 : ℝ)^2079 ≤ (13220262392457/100000000000000 : ℝ)^1567 := by
    have hnat : (87039071 : ℕ)^2079*100000000000000^1567 ≤ 13220262392457^1567*400000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      87039071 400000000 13220262392457 100000000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (164543369/312500000 : ℝ)^2079 ≤ (10674580335481/25000000000000 : ℝ)^1567 := by
    have hnat : (164543369 : ℕ)^2079*25000000000000^1567 ≤ 10674580335481^1567*312500000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      164543369 312500000 10674580335481 25000000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2696717981/5000000000 : ℝ)^2079 ≤ (44081416249197/100000000000000 : ℝ)^1567 := by
    have hnat : (2696717981 : ℕ)^2079*100000000000000^1567 ≤ 44081416249197^1567*5000000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2696717981 5000000000 44081416249197 100000000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2079/512 : ℝ)) 2079 1567 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-87039071/400000000 : ℝ), (164543369/312500000 : ℝ), (2696717981/5000000000 : ℝ)] ![(13220262392457/100000000000000 : ℝ), (10674580335481/25000000000000 : ℝ), (44081416249197/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-87039071/400000000 : ℝ)|^2079 ≤ (13220262392457/100000000000000 : ℝ)^1567
        have hw : |(-87039071/400000000 : ℝ)|=(87039071/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(164543369/312500000 : ℝ)|^2079 ≤ (10674580335481/25000000000000 : ℝ)^1567
        have hw : |(164543369/312500000 : ℝ)|=(164543369/312500000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2696717981/5000000000 : ℝ)|^2079 ≤ (44081416249197/100000000000000 : ℝ)^1567
        have hw : |(2696717981/5000000000 : ℝ)|=(2696717981/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1123_s6_5 (p : ℝ) (hpa : (8315/2048 : ℝ) ≤ p) (hpb : p ≤ (2079/512 : ℝ)) (x : Fin 3 → ℝ) :
    (2656180747/5000000000 : ℝ)*x 0 + (-2112887433/10000000000 : ℝ)*x 1 + (107868719/200000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2656180747/5000000000 : ℝ)^2079 ≤ (135013873057/312500000000 : ℝ)^1567 := by
    have hnat : (2656180747 : ℕ)^2079*312500000000^1567 ≤ 135013873057^1567*5000000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2656180747 5000000000 135013873057 312500000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2112887433/10000000000 : ℝ)^2079 ≤ (6357072244479/50000000000000 : ℝ)^1567 := by
    have hnat : (2112887433 : ℕ)^2079*50000000000000^1567 ≤ 6357072244479^1567*10000000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2112887433 10000000000 6357072244479 50000000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (107868719/200000000 : ℝ)^2079 ≤ (44081416119073/100000000000000 : ℝ)^1567 := by
    have hnat : (107868719 : ℕ)^2079*100000000000000^1567 ≤ 44081416119073^1567*200000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      107868719 200000000 44081416119073 100000000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2079/512 : ℝ)) 2079 1567 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2656180747/5000000000 : ℝ), (-2112887433/10000000000 : ℝ), (107868719/200000000 : ℝ)] ![(135013873057/312500000000 : ℝ), (6357072244479/50000000000000 : ℝ), (44081416119073/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2656180747/5000000000 : ℝ)|^2079 ≤ (135013873057/312500000000 : ℝ)^1567
        have hw : |(2656180747/5000000000 : ℝ)|=(2656180747/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2112887433/10000000000 : ℝ)|^2079 ≤ (6357072244479/50000000000000 : ℝ)^1567
        have hw : |(-2112887433/10000000000 : ℝ)|=(2112887433/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(107868719/200000000 : ℝ)|^2079 ≤ (44081416119073/100000000000000 : ℝ)^1567
        have hw : |(107868719/200000000 : ℝ)|=(107868719/200000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1123_s6_6 (p : ℝ) (hpa : (8315/2048 : ℝ) ≤ p) (hpb : p ≤ (2079/512 : ℝ)) (x : Fin 3 → ℝ) :
    (5312361527/10000000000 : ℝ)*x 0 + (5393435877/10000000000 : ℝ)*x 1 + (-2112887487/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5312361527/10000000000 : ℝ)^2079 ≤ (21602219867157/50000000000000 : ℝ)^1567 := by
    have hnat : (5312361527 : ℕ)^2079*50000000000000^1567 ≤ 21602219867157^1567*10000000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5312361527 10000000000 21602219867157 50000000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5393435877/10000000000 : ℝ)^2079 ≤ (44081415327487/100000000000000 : ℝ)^1567 := by
    have hnat : (5393435877 : ℕ)^2079*100000000000000^1567 ≤ 44081415327487^1567*10000000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5393435877 10000000000 44081415327487 100000000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2112887487/10000000000 : ℝ)^2079 ≤ (1271414492007/10000000000000 : ℝ)^1567 := by
    have hnat : (2112887487 : ℕ)^2079*10000000000000^1567 ≤ 1271414492007^1567*10000000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2112887487 10000000000 1271414492007 10000000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2079/512 : ℝ)) 2079 1567 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5312361527/10000000000 : ℝ), (5393435877/10000000000 : ℝ), (-2112887487/10000000000 : ℝ)] ![(21602219867157/50000000000000 : ℝ), (44081415327487/100000000000000 : ℝ), (1271414492007/10000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5312361527/10000000000 : ℝ)|^2079 ≤ (21602219867157/50000000000000 : ℝ)^1567
        have hw : |(5312361527/10000000000 : ℝ)|=(5312361527/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5393435877/10000000000 : ℝ)|^2079 ≤ (44081415327487/100000000000000 : ℝ)^1567
        have hw : |(5393435877/10000000000 : ℝ)|=(5393435877/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2112887487/10000000000 : ℝ)|^2079 ≤ (1271414492007/10000000000000 : ℝ)^1567
        have hw : |(-2112887487/10000000000 : ℝ)|=(2112887487/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1123_s6_7 (p : ℝ) (hpa : (8315/2048 : ℝ) ≤ p) (hpb : p ≤ (2079/512 : ℝ)) (x : Fin 3 → ℝ) :
    (2183673731/5000000000 : ℝ)*x 0 + (2248049949/5000000000 : ℝ)*x 1 + (4242300589/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2183673731/5000000000 : ℝ)^2079 ≤ (16658383600531/50000000000000 : ℝ)^1567 := by
    have hnat : (2183673731 : ℕ)^2079*50000000000000^1567 ≤ 16658383600531^1567*5000000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2183673731 5000000000 16658383600531 50000000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2248049949/5000000000 : ℝ)^2079 ≤ (8656531822849/25000000000000 : ℝ)^1567 := by
    have hnat : (2248049949 : ℕ)^2079*25000000000000^1567 ≤ 8656531822849^1567*5000000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2248049949 5000000000 8656531822849 25000000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4242300589/10000000000 : ℝ)^2079 ≤ (6411421098839/20000000000000 : ℝ)^1567 := by
    have hnat : (4242300589 : ℕ)^2079*20000000000000^1567 ≤ 6411421098839^1567*10000000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4242300589 10000000000 6411421098839 20000000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2079/512 : ℝ)) 2079 1567 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2183673731/5000000000 : ℝ), (2248049949/5000000000 : ℝ), (4242300589/10000000000 : ℝ)] ![(16658383600531/50000000000000 : ℝ), (8656531822849/25000000000000 : ℝ), (6411421098839/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2183673731/5000000000 : ℝ)|^2079 ≤ (16658383600531/50000000000000 : ℝ)^1567
        have hw : |(2183673731/5000000000 : ℝ)|=(2183673731/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2248049949/5000000000 : ℝ)|^2079 ≤ (8656531822849/25000000000000 : ℝ)^1567
        have hw : |(2248049949/5000000000 : ℝ)|=(2248049949/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4242300589/10000000000 : ℝ)|^2079 ≤ (6411421098839/20000000000000 : ℝ)^1567
        have hw : |(4242300589/10000000000 : ℝ)|=(4242300589/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1123_s6 (p A d : ℝ) (hA : A ≤ 3) (hpa : (8315/2048 : ℝ) ≤ p) (hpb : p ≤ (2079/512 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (14910313/10000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (14081/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11287/100000 : ℝ)*pair X i i ≤ pair X i h) :
    (283/2500 : ℝ)*pair X 0 0 ≤ pair X 0 1 ∧ pair X 0 1 ≤ (7023/50000 : ℝ)*pair X 0 0 := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (14081/100000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (11287/100000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (14081/100000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (11287/100000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (14081/100000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (11287/100000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (14081/100000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (11287/100000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (14081/100000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (11287/100000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (14081/100000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (11287/100000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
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
  have hpowlo : (11287/100000 : ℝ) ^ (8315/2048 : ℝ) ≤ (7118414991565071/50000000000000000000 : ℝ) := by
    have hpowers : (11287/100000 : ℝ)^8315 ≤ (7118414991565071/50000000000000000000 : ℝ)^2048 := by
      have hnat : (11287 : ℕ)^8315*50000000000000000000^2048 ≤ 7118414991565071^2048*100000^8315 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        11287 100000 7118414991565071 50000000000000000000 8315 2048 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (11287/100000 : ℝ)) (X := (7118414991565071/50000000000000000000 : ℝ)) (by norm_num) (by norm_num) 8315 2048 (by norm_num) hpowers
    exact h
  have hpowhi : (14081/100000 : ℝ) ^ (8315/2048 : ℝ) ≤ (8736593472690307/25000000000000000000 : ℝ) := by
    have hpowers : (14081/100000 : ℝ)^8315 ≤ (8736593472690307/25000000000000000000 : ℝ)^2048 := by
      have hnat : (14081 : ℕ)^8315*25000000000000000000^2048 ≤ 8736593472690307^2048*100000^8315 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        14081 100000 8736593472690307 25000000000000000000 8315 2048 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (14081/100000 : ℝ)) (X := (8736593472690307/25000000000000000000 : ℝ)) (by norm_num) (by norm_num) 8315 2048 (by norm_num) hpowers
    exact h
  have hcorner00 : (25007118414991565071/25000000000000000000 : ℝ) ≤ (1250087654539079/1250000000000000 : ℝ) ^ (8315/2048 : ℝ) := by
    have hpowers : (25007118414991565071/25000000000000000000 : ℝ)^2048 ≤ (1250087654539079/1250000000000000 : ℝ)^8315 := by
      have hnat : (25007118414991565071 : ℕ)^2048*1250000000000000^8315 ≤ 1250087654539079^8315*25000000000000000000^2048 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        25007118414991565071 25000000000000000000 1250087654539079 1250000000000000 2048 8315 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (1250087654539079/1250000000000000 : ℝ)) (X := (25007118414991565071/25000000000000000000 : ℝ)) (by norm_num) 8315 2048 (by norm_num) hpowers
    exact h
  have hcorner10 : (10004918320387389137/10000000000000000000 : ℝ) ≤ (10001211167017087/10000000000000000 : ℝ) ^ (8315/2048 : ℝ) := by
    have hpowers : (10004918320387389137/10000000000000000000 : ℝ)^2048 ≤ (10001211167017087/10000000000000000 : ℝ)^8315 := by
      have hnat : (10004918320387389137 : ℕ)^2048*10000000000000000^8315 ≤ 10001211167017087^8315*10000000000000000000^2048 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        10004918320387389137 10000000000000000000 10001211167017087 10000000000000000 2048 8315 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10001211167017087/10000000000000000 : ℝ)) (X := (10004918320387389137/10000000000000000000 : ℝ)) (by norm_num) 8315 2048 (by norm_num) hpowers
    exact h
  have hcorner11 : (12508736593472690307/12500000000000000000 : ℝ) ≤ (5000860548860771/5000000000000000 : ℝ) ^ (8315/2048 : ℝ) := by
    have hpowers : (12508736593472690307/12500000000000000000 : ℝ)^2048 ≤ (5000860548860771/5000000000000000 : ℝ)^8315 := by
      have hnat : (12508736593472690307 : ℕ)^2048*5000000000000000^8315 ≤ 5000860548860771^8315*12500000000000000000^2048 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        12508736593472690307 12500000000000000000 5000860548860771 5000000000000000 2048 8315 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5000860548860771/5000000000000000 : ℝ)) (X := (12508736593472690307/12500000000000000000 : ℝ)) (by norm_num) 8315 2048 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(7118414991565071/50000000000000000000 : ℝ) ≤ ((13965224039267563319/13970000000000000000 : ℝ)+2*(101986140891/55880000000000 : ℝ)*(11287/100000 : ℝ))^(8315/2048 : ℝ) := by
    rw [show (13965224039267563319/13970000000000000000 : ℝ)+2*(101986140891/55880000000000 : ℝ)*(11287/100000 : ℝ)=(1250087654539079/1250000000000000 : ℝ) by norm_num, show 1+2*(7118414991565071/50000000000000000000 : ℝ)=(25007118414991565071/25000000000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(8736593472690307/25000000000000000000 : ℝ)+(7118414991565071/50000000000000000000 : ℝ) ≤ ((13965224039267563319/13970000000000000000 : ℝ)+(101986140891/55880000000000 : ℝ)*((14081/100000 : ℝ)+(11287/100000 : ℝ)))^(8315/2048 : ℝ) := by
    rw [show (13965224039267563319/13970000000000000000 : ℝ)+(101986140891/55880000000000 : ℝ)*((14081/100000 : ℝ)+(11287/100000 : ℝ))=(10001211167017087/10000000000000000 : ℝ) by norm_num, show 1+(8736593472690307/25000000000000000000 : ℝ)+(7118414991565071/50000000000000000000 : ℝ)=(10004918320387389137/10000000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(8736593472690307/25000000000000000000 : ℝ) ≤ ((13965224039267563319/13970000000000000000 : ℝ)+2*(101986140891/55880000000000 : ℝ)*(14081/100000 : ℝ))^(8315/2048 : ℝ) := by
    rw [show (13965224039267563319/13970000000000000000 : ℝ)+2*(101986140891/55880000000000 : ℝ)*(14081/100000 : ℝ)=(5000860548860771/5000000000000000 : ℝ) by norm_num, show 1+2*(8736593472690307/25000000000000000000 : ℝ)=(12508736593472690307/12500000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (13965224039267563319/13970000000000000000 : ℝ)*(X 1 0+X 2 0)+(101986140891/55880000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (8315/2048 : ℝ)) (lo := (11287/100000 : ℝ)) (hi := (14081/100000 : ℝ)) (c := (13965224039267563319/13970000000000000000 : ℝ)) (alpha := (101986140891/55880000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (13965224039267563319/13970000000000000000 : ℝ)*(X 0 1+X 2 1)+(101986140891/55880000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (8315/2048 : ℝ)) (lo := (11287/100000 : ℝ)) (hi := (14081/100000 : ℝ)) (c := (13965224039267563319/13970000000000000000 : ℝ)) (alpha := (101986140891/55880000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (13965224039267563319/13970000000000000000 : ℝ)*(X 0 2+X 1 2)+(101986140891/55880000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (8315/2048 : ℝ)) (lo := (11287/100000 : ℝ)) (hi := (14081/100000 : ℝ)) (c := (13965224039267563319/13970000000000000000 : ℝ)) (alpha := (101986140891/55880000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-135998231/625000000 : ℝ)*X 0 0+(1078752431/2000000000 : ℝ)*X 0 1+(5265062843/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1123_s6_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((53449217/100000000 : ℝ)*X 1 0+(-448252109/2000000000 : ℝ)*X 1 1+(1316265711/2500000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1123_s6_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((5344921689/10000000000 : ℝ)*X 2 0+(1053012571/2000000000 : ℝ)*X 2 1+(-448252109/2000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1123_s6_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((2183668763/5000000000 : ℝ)*X 0 0+(1060413509/2500000000 : ℝ)*X 0 1+(4496744103/10000000000 : ℝ)*X 0 2+(2183668763/5000000000 : ℝ)*X 1 0+(1060413509/2500000000 : ℝ)*X 1 1+(4496744103/10000000000 : ℝ)*X 1 2+(2183668763/5000000000 : ℝ)*X 2 0+(1060413509/2500000000 : ℝ)*X 2 1+(4496744103/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1123_s6_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-87039071/400000000 : ℝ)*X 0 0+(164543369/312500000 : ℝ)*X 0 1+(2696717981/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1123_s6_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((2656180747/5000000000 : ℝ)*X 1 0+(-2112887433/10000000000 : ℝ)*X 1 1+(107868719/200000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1123_s6_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((5312361527/10000000000 : ℝ)*X 2 0+(5393435877/10000000000 : ℝ)*X 2 1+(-2112887487/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1123_s6_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((2183673731/5000000000 : ℝ)*X 0 0+(2248049949/5000000000 : ℝ)*X 0 1+(4242300589/10000000000 : ℝ)*X 0 2+(2183673731/5000000000 : ℝ)*X 1 0+(2248049949/5000000000 : ℝ)*X 1 1+(4242300589/10000000000 : ℝ)*X 1 2+(2183673731/5000000000 : ℝ)*X 2 0+(2248049949/5000000000 : ℝ)*X 2 1+(4242300589/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1123_s6_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  simp only [pair0,Pi.add_apply]
  constructor
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (615954797708761080681/69850000000000000000000000 : ℝ) := by norm_num
    linear_combination (1783232317/100000000000000 : ℝ)*(base19) + (407714159/25000000000000 : ℝ)*(base23) + (18224111/25000000000000 : ℝ)*(lower2) + (230184143/100000000000000 : ℝ)*(upper3) + (125986811/100000000000000 : ℝ)*(upper5) + (2922595468995481/50000000000000 : ℝ)*(major0) + (2922595468995481/50000000000000 : ℝ)*(major1) + (2922595468995481/50000000000000 : ℝ)*(major2) + (7770100121518969/100000000000000 : ℝ)*(sp0) + (485634140062961/6250000000000 : ℝ)*(sp1) + (7770146393383057/100000000000000 : ℝ)*(sp2) + (3920207341150447/100000000000000 : ℝ)*(sp3) + (47902720723/100000000000000 : ℝ)*(sp4) + (6554162523/25000000000000 : ℝ)*(sp7) + (3920233557800539/100000000000000 : ℝ)*(f.failure) + (7770148024239693/100000000000000 : ℝ)*(f.sum) + (1036346639201/698500000000000000000000000 : ℝ)*base65 + (4404370131115611439/698500000000000000000000000000000 : ℝ)*base67 + (3680186610918111439/698500000000000000000000000000000 : ℝ)*base69 + (15631087001424111439/698500000000000000000000000000000 : ℝ)*base71 + (118896040947/279400000000000000000000000 : ℝ)*base73 + (4027850262855388561/698500000000000000000000000000000 : ℝ)*base76 + (7839884903566388561/698500000000000000000000000000000 : ℝ)*base78 + (9689323291550388561/698500000000000000000000000000000 : ℝ)*base80 + (741001230463/1397000000000000000000000000 : ℝ)*base81 + (1/100000000000000 : ℝ)*base84 + (8058707/1000000000000000000000 : ℝ)*base89 + (8058707/1000000000000000000000 : ℝ)*base91 + (8058707/1000000000000000000000 : ℝ)*base93 + hcertificate_margin
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (1903862500181150203090135323/698500000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (1390921/200000000000 : ℝ)*(base19) + (381186439/50000000000000 : ℝ)*(base23) + (5706403/25000000000000 : ℝ)*(upper2) + (10404861/20000000000000 : ℝ)*(upper3) + (104952657/100000000000000 : ℝ)*(upper5) + (5874842078611039/100000000000000 : ℝ)*(major0) + (5874842078611039/100000000000000 : ℝ)*(major1) + (5874842078611039/100000000000000 : ℝ)*(major2) + (20173427141/100000000000000 : ℝ)*(sp1) + (16165213467/100000000000000 : ℝ)*(sp2) + (7809564178467501/100000000000000 : ℝ)*(sp4) + (390477165478993/5000000000000 : ℝ)*(sp5) + (1561909450176231/20000000000000 : ℝ)*(sp6) + (985029971974941/25000000000000 : ℝ)*(sp7) + (985029971974941/25000000000000 : ℝ)*(f.failure) + (7809564178467501/100000000000000 : ℝ)*(f.sum) + (6237299813507/2794000000000000000000000000 : ℝ)*base65 + (1509841952917871559/1397000000000000000000000000000000 : ℝ)*base68 + (20432026678116128441/1397000000000000000000000000000000 : ℝ)*base69 + (924523579233871559/1397000000000000000000000000000000 : ℝ)*base72 + (9263150438769/2794000000000000000000000000 : ℝ)*base74 + (2756140745557871559/1397000000000000000000000000000000 : ℝ)*base76 + (9032260166290128441/1397000000000000000000000000000000 : ℝ)*base77 + (6536301614481871559/1397000000000000000000000000000000 : ℝ)*base80 + (200820821163/111760000000000000000000000 : ℝ)*base82 + (1/100000000000000 : ℝ)*base88 + (966533/250000000000000000000 : ℝ)*base89 + (966533/250000000000000000000 : ℝ)*base91 + (966533/250000000000000000000 : ℝ)*base93 + hcertificate_margin
theorem rectangle_w1123_s6 (p A d : ℝ) (hA : A ≤ 3) (hpa : (8315/2048 : ℝ) ≤ p) (hpb : p ≤ (2079/512 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (14910313/10000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (14081/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11287/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (283/2500 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (7023/50000 : ℝ)*pair X i i := by
  exact frame_interval_of_base (base_rectangle_w1123_s6 p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 40000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle HlawkaSchatten.DiagonalCutoff6
theorem support_rectangle_w1123_s7_0 (p : ℝ) (hpa : (8315/2048 : ℝ) ≤ p) (hpb : p ≤ (2079/512 : ℝ)) (x : Fin 3 → ℝ) :
    (-435200743/2000000000 : ℝ)*x 0 + (215736363/400000000 : ℝ)*x 1 + (1316348681/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (435200743/2000000000 : ℝ)^2079 ≤ (13220479547431/100000000000000 : ℝ)^1567 := by
    have hnat : (435200743 : ℕ)^2079*100000000000000^1567 ≤ 13220479547431^1567*2000000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      435200743 2000000000 13220479547431 100000000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (215736363/400000000 : ℝ)^2079 ≤ (2755070293513/6250000000000 : ℝ)^1567 := by
    have hnat : (215736363 : ℕ)^2079*6250000000000^1567 ≤ 2755070293513^1567*400000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      215736363 400000000 2755070293513 6250000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1316348681/2500000000 : ℝ)^2079 ≤ (533729946877/1250000000000 : ℝ)^1567 := by
    have hnat : (1316348681 : ℕ)^2079*1250000000000^1567 ≤ 533729946877^1567*2500000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1316348681 2500000000 533729946877 1250000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2079/512 : ℝ)) 2079 1567 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-435200743/2000000000 : ℝ), (215736363/400000000 : ℝ), (1316348681/2500000000 : ℝ)] ![(13220479547431/100000000000000 : ℝ), (2755070293513/6250000000000 : ℝ), (533729946877/1250000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-435200743/2000000000 : ℝ)|^2079 ≤ (13220479547431/100000000000000 : ℝ)^1567
        have hw : |(-435200743/2000000000 : ℝ)|=(435200743/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(215736363/400000000 : ℝ)|^2079 ≤ (2755070293513/6250000000000 : ℝ)^1567
        have hw : |(215736363/400000000 : ℝ)|=(215736363/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1316348681/2500000000 : ℝ)|^2079 ≤ (533729946877/1250000000000 : ℝ)^1567
        have hw : |(1316348681/2500000000 : ℝ)|=(1316348681/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1123_s7_1 (p : ℝ) (hpa : (8315/2048 : ℝ) ≤ p) (hpb : p ≤ (2079/512 : ℝ)) (x : Fin 3 → ℝ) :
    (5344832643/10000000000 : ℝ)*x 0 + (-1120470067/5000000000 : ℝ)*x 1 + (5265394721/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5344832643/10000000000 : ℝ)^2079 ≤ (5444394542491/12500000000000 : ℝ)^1567 := by
    have hnat : (5344832643 : ℕ)^2079*12500000000000^1567 ≤ 5444394542491^1567*10000000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5344832643 10000000000 5444394542491 12500000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1120470067/5000000000 : ℝ)^2079 ≤ (13746447919329/100000000000000 : ℝ)^1567 := by
    have hnat : (1120470067 : ℕ)^2079*100000000000000^1567 ≤ 13746447919329^1567*5000000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1120470067 5000000000 13746447919329 100000000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5265394721/10000000000 : ℝ)^2079 ≤ (10674598929471/25000000000000 : ℝ)^1567 := by
    have hnat : (5265394721 : ℕ)^2079*25000000000000^1567 ≤ 10674598929471^1567*10000000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5265394721 10000000000 10674598929471 25000000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2079/512 : ℝ)) 2079 1567 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5344832643/10000000000 : ℝ), (-1120470067/5000000000 : ℝ), (5265394721/10000000000 : ℝ)] ![(5444394542491/12500000000000 : ℝ), (13746447919329/100000000000000 : ℝ), (10674598929471/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5344832643/10000000000 : ℝ)|^2079 ≤ (5444394542491/12500000000000 : ℝ)^1567
        have hw : |(5344832643/10000000000 : ℝ)|=(5344832643/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1120470067/5000000000 : ℝ)|^2079 ≤ (13746447919329/100000000000000 : ℝ)^1567
        have hw : |(-1120470067/5000000000 : ℝ)|=(1120470067/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5265394721/10000000000 : ℝ)|^2079 ≤ (10674598929471/25000000000000 : ℝ)^1567
        have hw : |(5265394721/10000000000 : ℝ)|=(5265394721/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1123_s7_2 (p : ℝ) (hpa : (8315/2048 : ℝ) ≤ p) (hpb : p ≤ (2079/512 : ℝ)) (x : Fin 3 → ℝ) :
    (5344832643/10000000000 : ℝ)*x 0 + (32908717/62500000 : ℝ)*x 1 + (-280117517/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5344832643/10000000000 : ℝ)^2079 ≤ (5444394542491/12500000000000 : ℝ)^1567 := by
    have hnat : (5344832643 : ℕ)^2079*12500000000000^1567 ≤ 5444394542491^1567*10000000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5344832643 10000000000 5444394542491 12500000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (32908717/62500000 : ℝ)^2079 ≤ (341587165657/800000000000 : ℝ)^1567 := by
    have hnat : (32908717 : ℕ)^2079*800000000000^1567 ≤ 341587165657^1567*62500000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      32908717 62500000 341587165657 800000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (280117517/1250000000 : ℝ)^2079 ≤ (6873223967803/50000000000000 : ℝ)^1567 := by
    have hnat : (280117517 : ℕ)^2079*50000000000000^1567 ≤ 6873223967803^1567*1250000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      280117517 1250000000 6873223967803 50000000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2079/512 : ℝ)) 2079 1567 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5344832643/10000000000 : ℝ), (32908717/62500000 : ℝ), (-280117517/1250000000 : ℝ)] ![(5444394542491/12500000000000 : ℝ), (341587165657/800000000000 : ℝ), (6873223967803/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5344832643/10000000000 : ℝ)|^2079 ≤ (5444394542491/12500000000000 : ℝ)^1567
        have hw : |(5344832643/10000000000 : ℝ)|=(5344832643/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(32908717/62500000 : ℝ)|^2079 ≤ (341587165657/800000000000 : ℝ)^1567
        have hw : |(32908717/62500000 : ℝ)|=(32908717/62500000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-280117517/1250000000 : ℝ)|^2079 ≤ (6873223967803/50000000000000 : ℝ)^1567
        have hw : |(-280117517/1250000000 : ℝ)|=(280117517/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1123_s7_3 (p : ℝ) (hpa : (8315/2048 : ℝ) ≤ p) (hpb : p ≤ (2079/512 : ℝ)) (x : Fin 3 → ℝ) :
    (2183677493/5000000000 : ℝ)*x 0 + (2121165281/5000000000 : ℝ)*x 1 + (1124015759/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2183677493/5000000000 : ℝ)^2079 ≤ (16658421676373/50000000000000 : ℝ)^1567 := by
    have hnat : (2183677493 : ℕ)^2079*50000000000000^1567 ≤ 16658421676373^1567*5000000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2183677493 5000000000 16658421676373 50000000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2121165281/5000000000 : ℝ)^2079 ≤ (32057405990459/100000000000000 : ℝ)^1567 := by
    have hnat : (2121165281 : ℕ)^2079*100000000000000^1567 ≤ 32057405990459^1567*5000000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2121165281 5000000000 32057405990459 100000000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1124015759/2500000000 : ℝ)^2079 ≤ (3462575064677/10000000000000 : ℝ)^1567 := by
    have hnat : (1124015759 : ℕ)^2079*10000000000000^1567 ≤ 3462575064677^1567*2500000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1124015759 2500000000 3462575064677 10000000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2079/512 : ℝ)) 2079 1567 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2183677493/5000000000 : ℝ), (2121165281/5000000000 : ℝ), (1124015759/2500000000 : ℝ)] ![(16658421676373/50000000000000 : ℝ), (32057405990459/100000000000000 : ℝ), (3462575064677/10000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2183677493/5000000000 : ℝ)|^2079 ≤ (16658421676373/50000000000000 : ℝ)^1567
        have hw : |(2183677493/5000000000 : ℝ)|=(2183677493/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2121165281/5000000000 : ℝ)|^2079 ≤ (32057405990459/100000000000000 : ℝ)^1567
        have hw : |(2121165281/5000000000 : ℝ)|=(2121165281/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1124015759/2500000000 : ℝ)|^2079 ≤ (3462575064677/10000000000000 : ℝ)^1567
        have hw : |(1124015759/2500000000 : ℝ)|=(1124015759/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1123_s7_4 (p : ℝ) (hpa : (8315/2048 : ℝ) ≤ p) (hpb : p ≤ (2079/512 : ℝ)) (x : Fin 3 → ℝ) :
    (-2176008273/10000000000 : ℝ)*x 0 + (5265716867/10000000000 : ℝ)*x 1 + (1078617211/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2176008273/10000000000 : ℝ)^2079 ≤ (13220516288141/100000000000000 : ℝ)^1567 := by
    have hnat : (2176008273 : ℕ)^2079*100000000000000^1567 ≤ 13220516288141^1567*10000000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2176008273 10000000000 13220516288141 100000000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5265716867/10000000000 : ℝ)^2079 ≤ (5337732709391/12500000000000 : ℝ)^1567 := by
    have hnat : (5265716867 : ℕ)^2079*12500000000000^1567 ≤ 5337732709391^1567*10000000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5265716867 10000000000 5337732709391 12500000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1078617211/2000000000 : ℝ)^2079 ≤ (176310488081/400000000000 : ℝ)^1567 := by
    have hnat : (1078617211 : ℕ)^2079*400000000000^1567 ≤ 176310488081^1567*2000000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1078617211 2000000000 176310488081 400000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2079/512 : ℝ)) 2079 1567 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-2176008273/10000000000 : ℝ), (5265716867/10000000000 : ℝ), (1078617211/2000000000 : ℝ)] ![(13220516288141/100000000000000 : ℝ), (5337732709391/12500000000000 : ℝ), (176310488081/400000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-2176008273/10000000000 : ℝ)|^2079 ≤ (13220516288141/100000000000000 : ℝ)^1567
        have hw : |(-2176008273/10000000000 : ℝ)|=(2176008273/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5265716867/10000000000 : ℝ)|^2079 ≤ (5337732709391/12500000000000 : ℝ)^1567
        have hw : |(5265716867/10000000000 : ℝ)|=(5265716867/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1078617211/2000000000 : ℝ)|^2079 ≤ (176310488081/400000000000 : ℝ)^1567
        have hw : |(1078617211/2000000000 : ℝ)|=(1078617211/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1123_s7_5 (p : ℝ) (hpa : (8315/2048 : ℝ) ≤ p) (hpb : p ≤ (2079/512 : ℝ)) (x : Fin 3 → ℝ) :
    (5312445109/10000000000 : ℝ)*x 0 + (-1056624283/5000000000 : ℝ)*x 1 + (1078617371/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5312445109/10000000000 : ℝ)^2079 ≤ (43205341596387/100000000000000 : ℝ)^1567 := by
    have hnat : (5312445109 : ℕ)^2079*100000000000000^1567 ≤ 43205341596387^1567*10000000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5312445109 10000000000 43205341596387 100000000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1056624283/5000000000 : ℝ)^2079 ≤ (6358513847161/50000000000000 : ℝ)^1567 := by
    have hnat : (1056624283 : ℕ)^2079*50000000000000^1567 ≤ 6358513847161^1567*5000000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1056624283 5000000000 6358513847161 50000000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1078617371/2000000000 : ℝ)^2079 ≤ (44077630694987/100000000000000 : ℝ)^1567 := by
    have hnat : (1078617371 : ℕ)^2079*100000000000000^1567 ≤ 44077630694987^1567*2000000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1078617371 2000000000 44077630694987 100000000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2079/512 : ℝ)) 2079 1567 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5312445109/10000000000 : ℝ), (-1056624283/5000000000 : ℝ), (1078617371/2000000000 : ℝ)] ![(43205341596387/100000000000000 : ℝ), (6358513847161/50000000000000 : ℝ), (44077630694987/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5312445109/10000000000 : ℝ)|^2079 ≤ (43205341596387/100000000000000 : ℝ)^1567
        have hw : |(5312445109/10000000000 : ℝ)|=(5312445109/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1056624283/5000000000 : ℝ)|^2079 ≤ (6358513847161/50000000000000 : ℝ)^1567
        have hw : |(-1056624283/5000000000 : ℝ)|=(1056624283/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1078617371/2000000000 : ℝ)|^2079 ≤ (44077630694987/100000000000000 : ℝ)^1567
        have hw : |(1078617371/2000000000 : ℝ)|=(1078617371/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1123_s7_6 (p : ℝ) (hpa : (8315/2048 : ℝ) ≤ p) (hpb : p ≤ (2079/512 : ℝ)) (x : Fin 3 → ℝ) :
    (664055587/1250000000 : ℝ)*x 0 + (2696543647/5000000000 : ℝ)*x 1 + (-132078033/625000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (664055587/1250000000 : ℝ)^2079 ≤ (10801334285011/25000000000000 : ℝ)^1567 := by
    have hnat : (664055587 : ℕ)^2079*25000000000000^1567 ≤ 10801334285011^1567*1250000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      664055587 1250000000 10801334285011 25000000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2696543647/5000000000 : ℝ)^2079 ≤ (44077635455249/100000000000000 : ℝ)^1567 := by
    have hnat : (2696543647 : ℕ)^2079*100000000000000^1567 ≤ 44077635455249^1567*5000000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2696543647 5000000000 44077635455249 100000000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (132078033/625000000 : ℝ)^2079 ≤ (1271702739093/10000000000000 : ℝ)^1567 := by
    have hnat : (132078033 : ℕ)^2079*10000000000000^1567 ≤ 1271702739093^1567*625000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      132078033 625000000 1271702739093 10000000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2079/512 : ℝ)) 2079 1567 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(664055587/1250000000 : ℝ), (2696543647/5000000000 : ℝ), (-132078033/625000000 : ℝ)] ![(10801334285011/25000000000000 : ℝ), (44077635455249/100000000000000 : ℝ), (1271702739093/10000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(664055587/1250000000 : ℝ)|^2079 ≤ (10801334285011/25000000000000 : ℝ)^1567
        have hw : |(664055587/1250000000 : ℝ)|=(664055587/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2696543647/5000000000 : ℝ)|^2079 ≤ (44077635455249/100000000000000 : ℝ)^1567
        have hw : |(2696543647/5000000000 : ℝ)|=(2696543647/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-132078033/625000000 : ℝ)|^2079 ≤ (1271702739093/10000000000000 : ℝ)^1567
        have hw : |(-132078033/625000000 : ℝ)|=(132078033/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1123_s7_7 (p : ℝ) (hpa : (8315/2048 : ℝ) ≤ p) (hpb : p ≤ (2079/512 : ℝ)) (x : Fin 3 → ℝ) :
    (4367365203/10000000000 : ℝ)*x 0 + (2247712567/5000000000 : ℝ)*x 1 + (4242970341/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4367365203/10000000000 : ℝ)^2079 ≤ (3331694676081/10000000000000 : ℝ)^1567 := by
    have hnat : (4367365203 : ℕ)^2079*10000000000000^1567 ≤ 3331694676081^1567*10000000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4367365203 10000000000 3331694676081 10000000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2247712567/5000000000 : ℝ)^2079 ≤ (1384769316773/4000000000000 : ℝ)^1567 := by
    have hnat : (2247712567 : ℕ)^2079*4000000000000^1567 ≤ 1384769316773^1567*5000000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2247712567 5000000000 1384769316773 4000000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4242970341/10000000000 : ℝ)^2079 ≤ (32063820301927/100000000000000 : ℝ)^1567 := by
    have hnat : (4242970341 : ℕ)^2079*100000000000000^1567 ≤ 32063820301927^1567*10000000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4242970341 10000000000 32063820301927 100000000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2079/512 : ℝ)) 2079 1567 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4367365203/10000000000 : ℝ), (2247712567/5000000000 : ℝ), (4242970341/10000000000 : ℝ)] ![(3331694676081/10000000000000 : ℝ), (1384769316773/4000000000000 : ℝ), (32063820301927/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4367365203/10000000000 : ℝ)|^2079 ≤ (3331694676081/10000000000000 : ℝ)^1567
        have hw : |(4367365203/10000000000 : ℝ)|=(4367365203/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2247712567/5000000000 : ℝ)|^2079 ≤ (1384769316773/4000000000000 : ℝ)^1567
        have hw : |(2247712567/5000000000 : ℝ)|=(2247712567/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4242970341/10000000000 : ℝ)|^2079 ≤ (32063820301927/100000000000000 : ℝ)^1567
        have hw : |(4242970341/10000000000 : ℝ)|=(4242970341/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1123_s7 (p A d : ℝ) (hA : A ≤ 3) (hpa : (8315/2048 : ℝ) ≤ p) (hpb : p ≤ (2079/512 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (14910313/10000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (7023/50000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (283/2500 : ℝ)*pair X i i ≤ pair X i h) :
    (11327/100000 : ℝ)*pair X 0 0 ≤ pair X 0 1 ∧ pair X 0 1 ≤ (14039/100000 : ℝ)*pair X 0 0 := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (7023/50000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (283/2500 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (7023/50000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (283/2500 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (7023/50000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (283/2500 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (7023/50000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (283/2500 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (7023/50000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (283/2500 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (7023/50000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (283/2500 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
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
  have base15 : ((1 : ℝ)*X 1 0+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    linarith only [(f.coord 1 0).2]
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
  have hpowlo : (283/2500 : ℝ) ^ (8315/2048 : ℝ) ≤ (1800823159775309/12500000000000000000 : ℝ) := by
    have hpowers : (283/2500 : ℝ)^8315 ≤ (1800823159775309/12500000000000000000 : ℝ)^2048 := by
      have hnat : (283 : ℕ)^8315*12500000000000000000^2048 ≤ 1800823159775309^2048*2500^8315 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        283 2500 1800823159775309 12500000000000000000 8315 2048 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (283/2500 : ℝ)) (X := (1800823159775309/12500000000000000000 : ℝ)) (by norm_num) (by norm_num) 8315 2048 (by norm_num) hpowers
    exact h
  have hpowhi : (7023/50000 : ℝ) ^ (8315/2048 : ℝ) ≤ (17297521234439177/50000000000000000000 : ℝ) := by
    have hpowers : (7023/50000 : ℝ)^8315 ≤ (17297521234439177/50000000000000000000 : ℝ)^2048 := by
      have hnat : (7023 : ℕ)^8315*50000000000000000000^2048 ≤ 17297521234439177^2048*50000^8315 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        7023 50000 17297521234439177 50000000000000000000 8315 2048 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (7023/50000 : ℝ)) (X := (17297521234439177/50000000000000000000 : ℝ)) (by norm_num) (by norm_num) 8315 2048 (by norm_num) hpowers
    exact h
  have hcorner00 : (6251800823159775309/6250000000000000000 : ℝ) ≤ (5000354798358467/5000000000000000 : ℝ) ^ (8315/2048 : ℝ) := by
    have hpowers : (6251800823159775309/6250000000000000000 : ℝ)^2048 ≤ (5000354798358467/5000000000000000 : ℝ)^8315 := by
      have hnat : (6251800823159775309 : ℕ)^2048*5000000000000000^8315 ≤ 5000354798358467^8315*6250000000000000000^2048 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        6251800823159775309 6250000000000000000 5000354798358467 5000000000000000 2048 8315 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5000354798358467/5000000000000000 : ℝ)) (X := (6251800823159775309/6250000000000000000 : ℝ)) (by norm_num) 8315 2048 (by norm_num) hpowers
    exact h
  have hcorner10 : (50024500813873540413/50000000000000000000 : ℝ) ≤ (10001206696417297/10000000000000000 : ℝ) ^ (8315/2048 : ℝ) := by
    have hpowers : (50024500813873540413/50000000000000000000 : ℝ)^2048 ≤ (10001206696417297/10000000000000000 : ℝ)^8315 := by
      have hnat : (50024500813873540413 : ℕ)^2048*10000000000000000^8315 ≤ 10001206696417297^8315*50000000000000000000^2048 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50024500813873540413 50000000000000000000 10001206696417297 10000000000000000 2048 8315 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10001206696417297/10000000000000000 : ℝ)) (X := (50024500813873540413/50000000000000000000 : ℝ)) (by norm_num) 8315 2048 (by norm_num) hpowers
    exact h
  have hcorner11 : (25017297521234439177/25000000000000000000 : ℝ) ≤ (500085189805883/500000000000000 : ℝ) ^ (8315/2048 : ℝ) := by
    have hpowers : (25017297521234439177/25000000000000000000 : ℝ)^2048 ≤ (500085189805883/500000000000000 : ℝ)^8315 := by
      have hnat : (25017297521234439177 : ℕ)^2048*500000000000000^8315 ≤ 500085189805883^8315*25000000000000000000^2048 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        25017297521234439177 25000000000000000000 500085189805883 500000000000000 2048 8315 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (500085189805883/500000000000000 : ℝ)) (X := (25017297521234439177/25000000000000000000 : ℝ)) (by norm_num) 8315 2048 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(1800823159775309/12500000000000000000 : ℝ) ≤ ((6812670005858535941/6815000000000000000 : ℝ)+2*(497099700363/272600000000000 : ℝ)*(283/2500 : ℝ))^(8315/2048 : ℝ) := by
    rw [show (6812670005858535941/6815000000000000000 : ℝ)+2*(497099700363/272600000000000 : ℝ)*(283/2500 : ℝ)=(5000354798358467/5000000000000000 : ℝ) by norm_num, show 1+2*(1800823159775309/12500000000000000000 : ℝ)=(6251800823159775309/6250000000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(17297521234439177/50000000000000000000 : ℝ)+(1800823159775309/12500000000000000000 : ℝ) ≤ ((6812670005858535941/6815000000000000000 : ℝ)+(497099700363/272600000000000 : ℝ)*((7023/50000 : ℝ)+(283/2500 : ℝ)))^(8315/2048 : ℝ) := by
    rw [show (6812670005858535941/6815000000000000000 : ℝ)+(497099700363/272600000000000 : ℝ)*((7023/50000 : ℝ)+(283/2500 : ℝ))=(10001206696417297/10000000000000000 : ℝ) by norm_num, show 1+(17297521234439177/50000000000000000000 : ℝ)+(1800823159775309/12500000000000000000 : ℝ)=(50024500813873540413/50000000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(17297521234439177/50000000000000000000 : ℝ) ≤ ((6812670005858535941/6815000000000000000 : ℝ)+2*(497099700363/272600000000000 : ℝ)*(7023/50000 : ℝ))^(8315/2048 : ℝ) := by
    rw [show (6812670005858535941/6815000000000000000 : ℝ)+2*(497099700363/272600000000000 : ℝ)*(7023/50000 : ℝ)=(500085189805883/500000000000000 : ℝ) by norm_num, show 1+2*(17297521234439177/50000000000000000000 : ℝ)=(25017297521234439177/25000000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (6812670005858535941/6815000000000000000 : ℝ)*(X 1 0+X 2 0)+(497099700363/272600000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (8315/2048 : ℝ)) (lo := (283/2500 : ℝ)) (hi := (7023/50000 : ℝ)) (c := (6812670005858535941/6815000000000000000 : ℝ)) (alpha := (497099700363/272600000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (6812670005858535941/6815000000000000000 : ℝ)*(X 0 1+X 2 1)+(497099700363/272600000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (8315/2048 : ℝ)) (lo := (283/2500 : ℝ)) (hi := (7023/50000 : ℝ)) (c := (6812670005858535941/6815000000000000000 : ℝ)) (alpha := (497099700363/272600000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (6812670005858535941/6815000000000000000 : ℝ)*(X 0 2+X 1 2)+(497099700363/272600000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (8315/2048 : ℝ)) (lo := (283/2500 : ℝ)) (hi := (7023/50000 : ℝ)) (c := (6812670005858535941/6815000000000000000 : ℝ)) (alpha := (497099700363/272600000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-435200743/2000000000 : ℝ)*X 0 0+(215736363/400000000 : ℝ)*X 0 1+(1316348681/2500000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1123_s7_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((5344832643/10000000000 : ℝ)*X 1 0+(-1120470067/5000000000 : ℝ)*X 1 1+(5265394721/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1123_s7_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((5344832643/10000000000 : ℝ)*X 2 0+(32908717/62500000 : ℝ)*X 2 1+(-280117517/1250000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1123_s7_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((2183677493/5000000000 : ℝ)*X 0 0+(2121165281/5000000000 : ℝ)*X 0 1+(1124015759/2500000000 : ℝ)*X 0 2+(2183677493/5000000000 : ℝ)*X 1 0+(2121165281/5000000000 : ℝ)*X 1 1+(1124015759/2500000000 : ℝ)*X 1 2+(2183677493/5000000000 : ℝ)*X 2 0+(2121165281/5000000000 : ℝ)*X 2 1+(1124015759/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1123_s7_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-2176008273/10000000000 : ℝ)*X 0 0+(5265716867/10000000000 : ℝ)*X 0 1+(1078617211/2000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1123_s7_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((5312445109/10000000000 : ℝ)*X 1 0+(-1056624283/5000000000 : ℝ)*X 1 1+(1078617371/2000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1123_s7_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((664055587/1250000000 : ℝ)*X 2 0+(2696543647/5000000000 : ℝ)*X 2 1+(-132078033/625000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1123_s7_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((4367365203/10000000000 : ℝ)*X 0 0+(2247712567/5000000000 : ℝ)*X 0 1+(4242970341/10000000000 : ℝ)*X 0 2+(4367365203/10000000000 : ℝ)*X 1 0+(2247712567/5000000000 : ℝ)*X 1 1+(4242970341/10000000000 : ℝ)*X 1 2+(4367365203/10000000000 : ℝ)*X 2 0+(2247712567/5000000000 : ℝ)*X 2 1+(4242970341/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1123_s7_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  simp only [pair0,Pi.add_apply]
  constructor
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (130286220687010248041973/13630000000000000000000000000 : ℝ) := by norm_num
    linear_combination (1892916301/100000000000000 : ℝ)*(base19) + (109934723/6250000000000 : ℝ)*(base23) + (7159977/10000000000000 : ℝ)*(lower2) + (243021493/100000000000000 : ℝ)*(upper3) + (141009551/100000000000000 : ℝ)*(upper5) + (5876470629377303/100000000000000 : ℝ)*(major0) + (5876470629377303/100000000000000 : ℝ)*(major1) + (5876470629377303/100000000000000 : ℝ)*(major2) + (7811677850070959/100000000000000 : ℝ)*(sp0) + (7811726928206153/100000000000000 : ℝ)*(sp1) + (1562345412433377/20000000000000 : ℝ)*(sp2) + (985296013666211/25000000000000 : ℝ)*(sp3) + (10194210299/20000000000000 : ℝ)*(sp4) + (14032170589/50000000000000 : ℝ)*(sp7) + (1970606059503011/50000000000000 : ℝ)*(f.failure) + (7811728821122453/100000000000000 : ℝ)*(f.sum) + (5868202973249/13630000000000000000000000000 : ℝ)*base65 + (5072171880905127877/681500000000000000000000000000000 : ℝ)*base68 + (8297562372974627877/681500000000000000000000000000000 : ℝ)*base70 + (8814723342094372123/681500000000000000000000000000000 : ℝ)*base71 + (9627695269849/13630000000000000000000000000 : ℝ)*base73 + (500401058407372123/681500000000000000000000000000000 : ℝ)*base75 + (13398645900400372123/681500000000000000000000000000000 : ℝ)*base77 + (13540646337870127877/681500000000000000000000000000000 : ℝ)*base80 + (51604071709871/13630000000000000000000000000 : ℝ)*base82 + (1/100000000000000 : ℝ)*base83 + (1/100000000000000 : ℝ)*base85 + (3452443/500000000000000000000 : ℝ)*base89 + (3452443/500000000000000000000 : ℝ)*base91 + (3452443/500000000000000000000 : ℝ)*base93 + hcertificate_margin
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (929336386685540393481/85187500000000000000000000 : ℝ) := by norm_num
    linear_combination (479304809/100000000000000 : ℝ)*(base15) + (24000081/50000000000000 : ℝ)*(lower2) + (312923259/100000000000000 : ℝ)*(upper3) + (501903641/100000000000000 : ℝ)*(lower4) + (3691328531009/62500000000 : ℝ)*(major0) + (3691328531009/62500000000 : ℝ)*(major1) + (3691328531009/62500000000 : ℝ)*(major2) + (4438447533/100000000000000 : ℝ)*(sp1) + (6755649219/20000000000000 : ℝ)*(sp2) + (548534433/100000000000000 : ℝ)*(sp3) + (7851149884511189/100000000000000 : ℝ)*(sp4) + (7851144966758847/100000000000000 : ℝ)*(sp5) + (3925558053132547/50000000000000 : ℝ)*(sp6) + (24756878140873/625000000000 : ℝ)*(sp7) + (3961101051074113/100000000000000 : ℝ)*(f.failure) + (7851149884511189/100000000000000 : ℝ)*(f.sum) + (10467649160417/1363000000000000000000000000 : ℝ)*base65 + (6765911253552937/851875000000000000000000000000 : ℝ)*base68 + (19122710100920813/851875000000000000000000000000 : ℝ)*base69 + (5075270777036781/425937500000000000000000000000 : ℝ)*base72 + (737911656337/681500000000000000000000000 : ℝ)*base73 + (1476049932553797/212968750000000000000000000000 : ℝ)*base75 + (24022703939975813/851875000000000000000000000000 : ℝ)*base77 + (1032428289725289/106484375000000000000000000000 : ℝ)*base80 + (753971545053/340750000000000000000000000 : ℝ)*base81 + (11027369/1000000000000000000000 : ℝ)*base89 + (11027369/1000000000000000000000 : ℝ)*base91 + (11027369/1000000000000000000000 : ℝ)*base93 + hcertificate_margin
theorem rectangle_w1123_s7 (p A d : ℝ) (hA : A ≤ 3) (hpa : (8315/2048 : ℝ) ≤ p) (hpb : p ≤ (2079/512 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (14910313/10000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (7023/50000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (283/2500 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (11327/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (14039/100000 : ℝ)*pair X i i := by
  exact frame_interval_of_base (base_rectangle_w1123_s7 p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 40000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle HlawkaSchatten.DiagonalCutoff6
theorem support_rectangle_w1123_s8_0 (p : ℝ) (hpa : (8315/2048 : ℝ) ≤ p) (hpb : p ≤ (2079/512 : ℝ)) (x : Fin 3 → ℝ) :
    (-2176008863/10000000000 : ℝ)*x 0 + (5393337873/10000000000 : ℝ)*x 1 + (1316365657/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2176008863/10000000000 : ℝ)^2079 ≤ (330513026099/2500000000000 : ℝ)^1567 := by
    have hnat : (2176008863 : ℕ)^2079*2500000000000^1567 ≤ 330513026099^1567*10000000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2176008863 10000000000 330513026099 2500000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5393337873/10000000000 : ℝ)^2079 ≤ (22040176304769/50000000000000 : ℝ)^1567 := by
    have hnat : (5393337873 : ℕ)^2079*50000000000000^1567 ≤ 22040176304769^1567*10000000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5393337873 10000000000 22040176304769 50000000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1316365657/2500000000 : ℝ)^2079 ≤ (8539825264219/20000000000000 : ℝ)^1567 := by
    have hnat : (1316365657 : ℕ)^2079*20000000000000^1567 ≤ 8539825264219^1567*2500000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1316365657 2500000000 8539825264219 20000000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2079/512 : ℝ)) 2079 1567 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-2176008863/10000000000 : ℝ), (5393337873/10000000000 : ℝ), (1316365657/2500000000 : ℝ)] ![(330513026099/2500000000000 : ℝ), (22040176304769/50000000000000 : ℝ), (8539825264219/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-2176008863/10000000000 : ℝ)|^2079 ≤ (330513026099/2500000000000 : ℝ)^1567
        have hw : |(-2176008863/10000000000 : ℝ)|=(2176008863/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5393337873/10000000000 : ℝ)|^2079 ≤ (22040176304769/50000000000000 : ℝ)^1567
        have hw : |(5393337873/10000000000 : ℝ)|=(5393337873/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1316365657/2500000000 : ℝ)|^2079 ≤ (8539825264219/20000000000000 : ℝ)^1567
        have hw : |(1316365657/2500000000 : ℝ)|=(1316365657/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1123_s8_1 (p : ℝ) (hpa : (8315/2048 : ℝ) ≤ p) (hpb : p ≤ (2079/512 : ℝ)) (x : Fin 3 → ℝ) :
    (5219546/9765625 : ℝ)*x 0 + (-2240873691/10000000000 : ℝ)*x 1 + (5265462607/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5219546/9765625 : ℝ)^2079 ≤ (21777483357473/50000000000000 : ℝ)^1567 := by
    have hnat : (5219546 : ℕ)^2079*50000000000000^1567 ≤ 21777483357473^1567*9765625^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5219546 9765625 21777483357473 50000000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2240873691/10000000000 : ℝ)^2079 ≤ (6872953586949/50000000000000 : ℝ)^1567 := by
    have hnat : (2240873691 : ℕ)^2079*50000000000000^1567 ≤ 6872953586949^1567*10000000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2240873691 10000000000 6872953586949 50000000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5265462607/10000000000 : ℝ)^2079 ≤ (21349563047579/50000000000000 : ℝ)^1567 := by
    have hnat : (5265462607 : ℕ)^2079*50000000000000^1567 ≤ 21349563047579^1567*10000000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5265462607 10000000000 21349563047579 50000000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2079/512 : ℝ)) 2079 1567 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5219546/9765625 : ℝ), (-2240873691/10000000000 : ℝ), (5265462607/10000000000 : ℝ)] ![(21777483357473/50000000000000 : ℝ), (6872953586949/50000000000000 : ℝ), (21349563047579/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5219546/9765625 : ℝ)|^2079 ≤ (21777483357473/50000000000000 : ℝ)^1567
        have hw : |(5219546/9765625 : ℝ)|=(5219546/9765625 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2240873691/10000000000 : ℝ)|^2079 ≤ (6872953586949/50000000000000 : ℝ)^1567
        have hw : |(-2240873691/10000000000 : ℝ)|=(2240873691/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5265462607/10000000000 : ℝ)|^2079 ≤ (21349563047579/50000000000000 : ℝ)^1567
        have hw : |(5265462607/10000000000 : ℝ)|=(5265462607/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1123_s8_2 (p : ℝ) (hpa : (8315/2048 : ℝ) ≤ p) (hpb : p ≤ (2079/512 : ℝ)) (x : Fin 3 → ℝ) :
    (5344815107/10000000000 : ℝ)*x 0 + (5265462567/10000000000 : ℝ)*x 1 + (-2240873739/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5344815107/10000000000 : ℝ)^2079 ≤ (2177748337369/5000000000000 : ℝ)^1567 := by
    have hnat : (5344815107 : ℕ)^2079*5000000000000^1567 ≤ 2177748337369^1567*10000000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5344815107 10000000000 2177748337369 5000000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5265462567/10000000000 : ℝ)^2079 ≤ (21349562832401/50000000000000 : ℝ)^1567 := by
    have hnat : (5265462567 : ℕ)^2079*50000000000000^1567 ≤ 21349562832401^1567*10000000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5265462567 10000000000 21349562832401 50000000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2240873739/10000000000 : ℝ)^2079 ≤ (13745907564543/100000000000000 : ℝ)^1567 := by
    have hnat : (2240873739 : ℕ)^2079*100000000000000^1567 ≤ 13745907564543^1567*10000000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2240873739 10000000000 13745907564543 100000000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2079/512 : ℝ)) 2079 1567 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5344815107/10000000000 : ℝ), (5265462567/10000000000 : ℝ), (-2240873739/10000000000 : ℝ)] ![(2177748337369/5000000000000 : ℝ), (21349562832401/50000000000000 : ℝ), (13745907564543/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5344815107/10000000000 : ℝ)|^2079 ≤ (2177748337369/5000000000000 : ℝ)^1567
        have hw : |(5344815107/10000000000 : ℝ)|=(5344815107/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5265462567/10000000000 : ℝ)|^2079 ≤ (21349562832401/50000000000000 : ℝ)^1567
        have hw : |(5265462567/10000000000 : ℝ)|=(5265462567/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2240873739/10000000000 : ℝ)|^2079 ≤ (13745907564543/100000000000000 : ℝ)^1567
        have hw : |(-2240873739/10000000000 : ℝ)|=(2240873739/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1123_s8_3 (p : ℝ) (hpa : (8315/2048 : ℝ) ≤ p) (hpb : p ≤ (2079/512 : ℝ)) (x : Fin 3 → ℝ) :
    (218367929/500000000 : ℝ)*x 0 + (265154239/625000000 : ℝ)*x 1 + (4495924793/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (218367929/500000000 : ℝ)^2079 ≤ (16658439864123/50000000000000 : ℝ)^1567 := by
    have hnat : (218367929 : ℕ)^2079*50000000000000^1567 ≤ 16658439864123^1567*500000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      218367929 500000000 16658439864123 50000000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (265154239/625000000 : ℝ)^2079 ≤ (8014695532111/25000000000000 : ℝ)^1567 := by
    have hnat : (265154239 : ℕ)^2079*25000000000000^1567 ≤ 8014695532111^1567*625000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      265154239 625000000 8014695532111 25000000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4495924793/10000000000 : ℝ)^2079 ≤ (276994705049/800000000000 : ℝ)^1567 := by
    have hnat : (4495924793 : ℕ)^2079*800000000000^1567 ≤ 276994705049^1567*10000000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4495924793 10000000000 276994705049 800000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2079/512 : ℝ)) 2079 1567 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(218367929/500000000 : ℝ), (265154239/625000000 : ℝ), (4495924793/10000000000 : ℝ)] ![(16658439864123/50000000000000 : ℝ), (8014695532111/25000000000000 : ℝ), (276994705049/800000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(218367929/500000000 : ℝ)|^2079 ≤ (16658439864123/50000000000000 : ℝ)^1567
        have hw : |(218367929/500000000 : ℝ)|=(218367929/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(265154239/625000000 : ℝ)|^2079 ≤ (8014695532111/25000000000000 : ℝ)^1567
        have hw : |(265154239/625000000 : ℝ)|=(265154239/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4495924793/10000000000 : ℝ)|^2079 ≤ (276994705049/800000000000 : ℝ)^1567
        have hw : |(4495924793/10000000000 : ℝ)|=(4495924793/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1123_s8_4 (p : ℝ) (hpa : (8315/2048 : ℝ) ≤ p) (hpb : p ≤ (2079/512 : ℝ)) (x : Fin 3 → ℝ) :
    (-544003609/2500000000 : ℝ)*x 0 + (658222973/1250000000 : ℝ)*x 1 + (5393015077/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (544003609/2500000000 : ℝ)^2079 ≤ (13220565966327/100000000000000 : ℝ)^1567 := by
    have hnat : (544003609 : ℕ)^2079*100000000000000^1567 ≤ 13220565966327^1567*2500000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      544003609 2500000000 13220565966327 100000000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (658222973/1250000000 : ℝ)^2079 ≤ (42702581641419/100000000000000 : ℝ)^1567 := by
    have hnat : (658222973 : ℕ)^2079*100000000000000^1567 ≤ 42702581641419^1567*1250000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      658222973 1250000000 42702581641419 100000000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5393015077/10000000000 : ℝ)^2079 ≤ (22038426188803/50000000000000 : ℝ)^1567 := by
    have hnat : (5393015077 : ℕ)^2079*50000000000000^1567 ≤ 22038426188803^1567*10000000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5393015077 10000000000 22038426188803 50000000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2079/512 : ℝ)) 2079 1567 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-544003609/2500000000 : ℝ), (658222973/1250000000 : ℝ), (5393015077/10000000000 : ℝ)] ![(13220565966327/100000000000000 : ℝ), (42702581641419/100000000000000 : ℝ), (22038426188803/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-544003609/2500000000 : ℝ)|^2079 ≤ (13220565966327/100000000000000 : ℝ)^1567
        have hw : |(-544003609/2500000000 : ℝ)|=(544003609/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(658222973/1250000000 : ℝ)|^2079 ≤ (42702581641419/100000000000000 : ℝ)^1567
        have hw : |(658222973/1250000000 : ℝ)|=(658222973/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5393015077/10000000000 : ℝ)|^2079 ≤ (22038426188803/50000000000000 : ℝ)^1567
        have hw : |(5393015077/10000000000 : ℝ)|=(5393015077/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1123_s8_5 (p : ℝ) (hpa : (8315/2048 : ℝ) ≤ p) (hpb : p ≤ (2079/512 : ℝ)) (x : Fin 3 → ℝ) :
    (2656231923/5000000000 : ℝ)*x 0 + (-528330079/2500000000 : ℝ)*x 1 + (269650769/500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2656231923/5000000000 : ℝ)^2079 ≤ (5400692971501/12500000000000 : ℝ)^1567 := by
    have hnat : (2656231923 : ℕ)^2079*12500000000000^1567 ≤ 5400692971501^1567*5000000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2656231923 5000000000 5400692971501 12500000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (528330079/2500000000 : ℝ)^2079 ≤ (6358800274749/50000000000000 : ℝ)^1567 := by
    have hnat : (528330079 : ℕ)^2079*50000000000000^1567 ≤ 6358800274749^1567*2500000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      528330079 2500000000 6358800274749 50000000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (269650769/500000000 : ℝ)^2079 ≤ (11019213915787/25000000000000 : ℝ)^1567 := by
    have hnat : (269650769 : ℕ)^2079*25000000000000^1567 ≤ 11019213915787^1567*500000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      269650769 500000000 11019213915787 25000000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2079/512 : ℝ)) 2079 1567 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2656231923/5000000000 : ℝ), (-528330079/2500000000 : ℝ), (269650769/500000000 : ℝ)] ![(5400692971501/12500000000000 : ℝ), (6358800274749/50000000000000 : ℝ), (11019213915787/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2656231923/5000000000 : ℝ)|^2079 ≤ (5400692971501/12500000000000 : ℝ)^1567
        have hw : |(2656231923/5000000000 : ℝ)|=(2656231923/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-528330079/2500000000 : ℝ)|^2079 ≤ (6358800274749/50000000000000 : ℝ)^1567
        have hw : |(-528330079/2500000000 : ℝ)|=(528330079/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(269650769/500000000 : ℝ)|^2079 ≤ (11019213915787/25000000000000 : ℝ)^1567
        have hw : |(269650769/500000000 : ℝ)|=(269650769/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1123_s8_6 (p : ℝ) (hpa : (8315/2048 : ℝ) ≤ p) (hpb : p ≤ (2079/512 : ℝ)) (x : Fin 3 → ℝ) :
    (5312463179/10000000000 : ℝ)*x 0 + (2696508077/5000000000 : ℝ)*x 1 + (-1056660083/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5312463179/10000000000 : ℝ)^2079 ≤ (21602768287477/50000000000000 : ℝ)^1567 := by
    have hnat : (5312463179 : ℕ)^2079*50000000000000^1567 ≤ 21602768287477^1567*10000000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5312463179 10000000000 21602768287477 50000000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2696508077/5000000000 : ℝ)^2079 ≤ (550960800699/1250000000000 : ℝ)^1567 := by
    have hnat : (2696508077 : ℕ)^2079*1250000000000^1567 ≤ 550960800699^1567*5000000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2696508077 5000000000 550960800699 1250000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1056660083/5000000000 : ℝ)^2079 ≤ (3179399837971/25000000000000 : ℝ)^1567 := by
    have hnat : (1056660083 : ℕ)^2079*25000000000000^1567 ≤ 3179399837971^1567*5000000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1056660083 5000000000 3179399837971 25000000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2079/512 : ℝ)) 2079 1567 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5312463179/10000000000 : ℝ), (2696508077/5000000000 : ℝ), (-1056660083/5000000000 : ℝ)] ![(21602768287477/50000000000000 : ℝ), (550960800699/1250000000000 : ℝ), (3179399837971/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5312463179/10000000000 : ℝ)|^2079 ≤ (21602768287477/50000000000000 : ℝ)^1567
        have hw : |(5312463179/10000000000 : ℝ)|=(5312463179/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2696508077/5000000000 : ℝ)|^2079 ≤ (550960800699/1250000000000 : ℝ)^1567
        have hw : |(2696508077/5000000000 : ℝ)|=(2696508077/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1056660083/5000000000 : ℝ)|^2079 ≤ (3179399837971/25000000000000 : ℝ)^1567
        have hw : |(-1056660083/5000000000 : ℝ)|=(1056660083/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1123_s8_7 (p : ℝ) (hpa : (8315/2048 : ℝ) ≤ p) (hpb : p ≤ (2079/512 : ℝ)) (x : Fin 3 → ℝ) :
    (2183683863/5000000000 : ℝ)*x 0 + (4495289207/10000000000 : ℝ)*x 1 + (4243106311/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2183683863/5000000000 : ℝ)^2079 ≤ (33316972296551/100000000000000 : ℝ)^1567 := by
    have hnat : (2183683863 : ℕ)^2079*100000000000000^1567 ≤ 33316972296551^1567*5000000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2183683863 5000000000 33316972296551 100000000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4495289207/10000000000 : ℝ)^2079 ≤ (34617844131979/100000000000000 : ℝ)^1567 := by
    have hnat : (4495289207 : ℕ)^2079*100000000000000^1567 ≤ 34617844131979^1567*10000000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4495289207 10000000000 34617844131979 100000000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4243106311/10000000000 : ℝ)^2079 ≤ (32065183553897/100000000000000 : ℝ)^1567 := by
    have hnat : (4243106311 : ℕ)^2079*100000000000000^1567 ≤ 32065183553897^1567*10000000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4243106311 10000000000 32065183553897 100000000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2079/512 : ℝ)) 2079 1567 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2183683863/5000000000 : ℝ), (4495289207/10000000000 : ℝ), (4243106311/10000000000 : ℝ)] ![(33316972296551/100000000000000 : ℝ), (34617844131979/100000000000000 : ℝ), (32065183553897/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2183683863/5000000000 : ℝ)|^2079 ≤ (33316972296551/100000000000000 : ℝ)^1567
        have hw : |(2183683863/5000000000 : ℝ)|=(2183683863/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4495289207/10000000000 : ℝ)|^2079 ≤ (34617844131979/100000000000000 : ℝ)^1567
        have hw : |(4495289207/10000000000 : ℝ)|=(4495289207/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4243106311/10000000000 : ℝ)|^2079 ≤ (32065183553897/100000000000000 : ℝ)^1567
        have hw : |(4243106311/10000000000 : ℝ)|=(4243106311/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1123_s8_8 (p : ℝ) (hpa : (8315/2048 : ℝ) ≤ p) (hpb : p ≤ (2079/512 : ℝ)) (x : Fin 3 → ℝ) :
    (-37994901/10000000000 : ℝ)*x 0 + (356599793/625000000 : ℝ)*x 1 + (6147594211/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (37994901/10000000000 : ℝ)^2079 ≤ (12301475427/20000000000000 : ℝ)^1567 := by
    have hnat : (37994901 : ℕ)^2079*20000000000000^1567 ≤ 12301475427^1567*10000000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      37994901 10000000000 12301475427 20000000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (356599793/625000000 : ℝ)^2079 ≤ (9499595699059/20000000000000 : ℝ)^1567 := by
    have hnat : (356599793 : ℕ)^2079*20000000000000^1567 ≤ 9499595699059^1567*625000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      356599793 625000000 9499595699059 20000000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (6147594211/10000000000 : ℝ)^2079 ≤ (26220257057163/50000000000000 : ℝ)^1567 := by
    have hnat : (6147594211 : ℕ)^2079*50000000000000^1567 ≤ 26220257057163^1567*10000000000^2079 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6147594211 10000000000 26220257057163 50000000000000 2079 1567 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2079/512 : ℝ)) 2079 1567 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-37994901/10000000000 : ℝ), (356599793/625000000 : ℝ), (6147594211/10000000000 : ℝ)] ![(12301475427/20000000000000 : ℝ), (9499595699059/20000000000000 : ℝ), (26220257057163/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-37994901/10000000000 : ℝ)|^2079 ≤ (12301475427/20000000000000 : ℝ)^1567
        have hw : |(-37994901/10000000000 : ℝ)|=(37994901/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(356599793/625000000 : ℝ)|^2079 ≤ (9499595699059/20000000000000 : ℝ)^1567
        have hw : |(356599793/625000000 : ℝ)|=(356599793/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(6147594211/10000000000 : ℝ)|^2079 ≤ (26220257057163/50000000000000 : ℝ)^1567
        have hw : |(6147594211/10000000000 : ℝ)|=(6147594211/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1123_s8 (p A d : ℝ) (hA : A ≤ 3) (hpa : (8315/2048 : ℝ) ≤ p) (hpb : p ≤ (2079/512 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (14910313/10000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (14039/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11327/100000 : ℝ)*pair X i i ≤ pair X i h) :
    (11329/100000 : ℝ)*pair X 0 0 ≤ pair X 0 1 ∧ pair X 0 1 ≤ (14037/100000 : ℝ)*pair X 0 0 := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (14039/100000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (11327/100000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (14039/100000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (11327/100000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (14039/100000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (11327/100000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (14039/100000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (11327/100000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (14039/100000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (11327/100000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (14039/100000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (11327/100000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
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
  have hpowlo : (11327/100000 : ℝ) ^ (8315/2048 : ℝ) ≤ (14442789219195359/100000000000000000000 : ℝ) := by
    have hpowers : (11327/100000 : ℝ)^8315 ≤ (14442789219195359/100000000000000000000 : ℝ)^2048 := by
      have hnat : (11327 : ℕ)^8315*100000000000000000000^2048 ≤ 14442789219195359^2048*100000^8315 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        11327 100000 14442789219195359 100000000000000000000 8315 2048 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (11327/100000 : ℝ)) (X := (14442789219195359/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 8315 2048 (by norm_num) hpowers
    exact h
  have hpowhi : (14039/100000 : ℝ) ^ (8315/2048 : ℝ) ≤ (34525096872286929/100000000000000000000 : ℝ) := by
    have hpowers : (14039/100000 : ℝ)^8315 ≤ (34525096872286929/100000000000000000000 : ℝ)^2048 := by
      have hnat : (14039 : ℕ)^8315*100000000000000000000^2048 ≤ 34525096872286929^2048*100000^8315 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        14039 100000 34525096872286929 100000000000000000000 8315 2048 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (14039/100000 : ℝ)) (X := (34525096872286929/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 8315 2048 (by norm_num) hpowers
    exact h
  have hcorner00 : (50014442789219195359/50000000000000000000 : ℝ) ≤ (10000711379748881/10000000000000000 : ℝ) ^ (8315/2048 : ℝ) := by
    have hpowers : (50014442789219195359/50000000000000000000 : ℝ)^2048 ≤ (10000711379748881/10000000000000000 : ℝ)^8315 := by
      have hnat : (50014442789219195359 : ℕ)^2048*10000000000000000^8315 ≤ 10000711379748881^8315*50000000000000000000^2048 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50014442789219195359 50000000000000000000 10000711379748881 10000000000000000 2048 8315 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10000711379748881/10000000000000000 : ℝ)) (X := (50014442789219195359/50000000000000000000 : ℝ)) (by norm_num) 8315 2048 (by norm_num) hpowers
    exact h
  have hcorner10 : (6253060492880717643/6250000000000000000 : ℝ) ≤ (2500301466415181/2500000000000000 : ℝ) ^ (8315/2048 : ℝ) := by
    have hpowers : (6253060492880717643/6250000000000000000 : ℝ)^2048 ≤ (2500301466415181/2500000000000000 : ℝ)^8315 := by
      have hnat : (6253060492880717643 : ℕ)^2048*2500000000000000^8315 ≤ 2500301466415181^8315*6250000000000000000^2048 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        6253060492880717643 6250000000000000000 2500301466415181 2500000000000000 2048 8315 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2500301466415181/2500000000000000 : ℝ)) (X := (6253060492880717643/6250000000000000000 : ℝ)) (by norm_num) 8315 2048 (by norm_num) hpowers
    exact h
  have hcorner11 : (50034525096872286929/50000000000000000000 : ℝ) ≤ (10001700351572567/10000000000000000 : ℝ) ^ (8315/2048 : ℝ) := by
    have hpowers : (50034525096872286929/50000000000000000000 : ℝ)^2048 ≤ (10001700351572567/10000000000000000 : ℝ)^8315 := by
      have hnat : (50034525096872286929 : ℕ)^2048*10000000000000000^8315 ≤ 10001700351572567^8315*50000000000000000000^2048 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50034525096872286929 50000000000000000000 10001700351572567 10000000000000000 2048 8315 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10001700351572567/10000000000000000 : ℝ)) (X := (50034525096872286929/50000000000000000000 : ℝ)) (by norm_num) 8315 2048 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(14442789219195359/100000000000000000000 : ℝ) ≤ ((180738181186880493/180800000000000000 : ℝ)+2*(164828637281/90400000000000 : ℝ)*(11327/100000 : ℝ))^(8315/2048 : ℝ) := by
    rw [show (180738181186880493/180800000000000000 : ℝ)+2*(164828637281/90400000000000 : ℝ)*(11327/100000 : ℝ)=(10000711379748881/10000000000000000 : ℝ) by norm_num, show 1+2*(14442789219195359/100000000000000000000 : ℝ)=(50014442789219195359/50000000000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(34525096872286929/100000000000000000000 : ℝ)+(14442789219195359/100000000000000000000 : ℝ) ≤ ((180738181186880493/180800000000000000 : ℝ)+(164828637281/90400000000000 : ℝ)*((14039/100000 : ℝ)+(11327/100000 : ℝ)))^(8315/2048 : ℝ) := by
    rw [show (180738181186880493/180800000000000000 : ℝ)+(164828637281/90400000000000 : ℝ)*((14039/100000 : ℝ)+(11327/100000 : ℝ))=(2500301466415181/2500000000000000 : ℝ) by norm_num, show 1+(34525096872286929/100000000000000000000 : ℝ)+(14442789219195359/100000000000000000000 : ℝ)=(6253060492880717643/6250000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(34525096872286929/100000000000000000000 : ℝ) ≤ ((180738181186880493/180800000000000000 : ℝ)+2*(164828637281/90400000000000 : ℝ)*(14039/100000 : ℝ))^(8315/2048 : ℝ) := by
    rw [show (180738181186880493/180800000000000000 : ℝ)+2*(164828637281/90400000000000 : ℝ)*(14039/100000 : ℝ)=(10001700351572567/10000000000000000 : ℝ) by norm_num, show 1+2*(34525096872286929/100000000000000000000 : ℝ)=(50034525096872286929/50000000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (180738181186880493/180800000000000000 : ℝ)*(X 1 0+X 2 0)+(164828637281/90400000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (8315/2048 : ℝ)) (lo := (11327/100000 : ℝ)) (hi := (14039/100000 : ℝ)) (c := (180738181186880493/180800000000000000 : ℝ)) (alpha := (164828637281/90400000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (180738181186880493/180800000000000000 : ℝ)*(X 0 1+X 2 1)+(164828637281/90400000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (8315/2048 : ℝ)) (lo := (11327/100000 : ℝ)) (hi := (14039/100000 : ℝ)) (c := (180738181186880493/180800000000000000 : ℝ)) (alpha := (164828637281/90400000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (180738181186880493/180800000000000000 : ℝ)*(X 0 2+X 1 2)+(164828637281/90400000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (8315/2048 : ℝ)) (lo := (11327/100000 : ℝ)) (hi := (14039/100000 : ℝ)) (c := (180738181186880493/180800000000000000 : ℝ)) (alpha := (164828637281/90400000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-2176008863/10000000000 : ℝ)*X 0 0+(5393337873/10000000000 : ℝ)*X 0 1+(1316365657/2500000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1123_s8_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((5219546/9765625 : ℝ)*X 1 0+(-2240873691/10000000000 : ℝ)*X 1 1+(5265462607/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1123_s8_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((5344815107/10000000000 : ℝ)*X 2 0+(5265462567/10000000000 : ℝ)*X 2 1+(-2240873739/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1123_s8_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((218367929/500000000 : ℝ)*X 0 0+(265154239/625000000 : ℝ)*X 0 1+(4495924793/10000000000 : ℝ)*X 0 2+(218367929/500000000 : ℝ)*X 1 0+(265154239/625000000 : ℝ)*X 1 1+(4495924793/10000000000 : ℝ)*X 1 2+(218367929/500000000 : ℝ)*X 2 0+(265154239/625000000 : ℝ)*X 2 1+(4495924793/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1123_s8_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-544003609/2500000000 : ℝ)*X 0 0+(658222973/1250000000 : ℝ)*X 0 1+(5393015077/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1123_s8_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((2656231923/5000000000 : ℝ)*X 1 0+(-528330079/2500000000 : ℝ)*X 1 1+(269650769/500000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1123_s8_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((5312463179/10000000000 : ℝ)*X 2 0+(2696508077/5000000000 : ℝ)*X 2 1+(-1056660083/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1123_s8_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((2183683863/5000000000 : ℝ)*X 0 0+(4495289207/10000000000 : ℝ)*X 0 1+(4243106311/10000000000 : ℝ)*X 0 2+(2183683863/5000000000 : ℝ)*X 1 0+(4495289207/10000000000 : ℝ)*X 1 1+(4243106311/10000000000 : ℝ)*X 1 2+(2183683863/5000000000 : ℝ)*X 2 0+(4495289207/10000000000 : ℝ)*X 2 1+(4243106311/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1123_s8_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp8 : ((-37994901/10000000000 : ℝ)*X 0 0+(356599793/625000000 : ℝ)*X 0 1+(6147594211/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1123_s8_8 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  simp only [pair0,Pi.add_apply]
  constructor
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (57454663579659136418983587/9040000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (23384079/6250000000000 : ℝ)*(lower2) + (65624043/25000000000000 : ℝ)*(lower3) + (102450359/25000000000000 : ℝ)*(lower4) + (840001/12500000000000 : ℝ)*(lower5) + (5882787304114853/100000000000000 : ℝ)*(major0) + (5882787304114853/100000000000000 : ℝ)*(major1) + (5882787304114853/100000000000000 : ℝ)*(major2) + (3910061266876233/50000000000000 : ℝ)*(sp0) + (1955030580536497/25000000000000 : ℝ)*(sp1) + (1564022115142539/20000000000000 : ℝ)*(sp2) + (394544856577783/10000000000000 : ℝ)*(sp3) + (438556549/12500000000000 : ℝ)*(sp5) + (3050977137/20000000000000 : ℝ)*(sp6) + (659369183/20000000000000 : ℝ)*(sp8) + (394544856577783/10000000000000 : ℝ)*(f.failure) + (391006291529919/5000000000000 : ℝ)*(f.sum) + (157942020496653/4520000000000000000000000000 : ℝ)*base65 + (262164573017991471/18080000000000000000000000000000 : ℝ)*base68 + (294064231559591471/18080000000000000000000000000000 : ℝ)*base70 + (398263700511928529/18080000000000000000000000000000 : ℝ)*base71 + (18325542782107/4520000000000000000000000000 : ℝ)*base74 + (256530530570631471/18080000000000000000000000000000 : ℝ)*base76 + (711467995496248529/18080000000000000000000000000000 : ℝ)*base77 + (123712800461351471/18080000000000000000000000000000 : ℝ)*base80 + (5906185280307/4520000000000000000000000000 : ℝ)*base82 + (1/100000000000000 : ℝ)*base83 + (376079/100000000000000000000 : ℝ)*base89 + (376079/100000000000000000000 : ℝ)*base91 + (376079/100000000000000000000 : ℝ)*base93 + hcertificate_margin
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (2011620737659781465781/1130000000000000000000000000 : ℝ) := by norm_num
    linear_combination (2107423/100000000000000 : ℝ)*(lower2) + (31967413/20000000000000 : ℝ)*(lower3) + (104536771/25000000000000 : ℝ)*(lower4) + (14246469/4000000000000 : ℝ)*(lower5) + (1478131600741057/25000000000000 : ℝ)*(major0) + (1478131600741057/25000000000000 : ℝ)*(major1) + (1478131600741057/25000000000000 : ℝ)*(major2) + (33444558389/100000000000000 : ℝ)*(sp2) + (11150399431/100000000000000 : ℝ)*(sp3) + (7859653584912783/100000000000000 : ℝ)*(sp4) + (7859658859173737/100000000000000 : ℝ)*(sp5) + (1964906353653837/25000000000000 : ℝ)*(sp6) + (3965382737015427/100000000000000 : ℝ)*(sp7) + (2637130477/50000000000000 : ℝ)*(sp8) + (1982696943707429/50000000000000 : ℝ)*(f.failure) + (7859658859173737/100000000000000 : ℝ)*(f.sum) + (87279479183/1130000000000000000000000000 : ℝ)*base66 + (39707649632104899/4520000000000000000000000000000 : ℝ)*base68 + (102506541363735101/4520000000000000000000000000000 : ℝ)*base69 + (372427515521855101/4520000000000000000000000000000 : ℝ)*base71 + (1590990368313/1130000000000000000000000000 : ℝ)*base74 + (6816747056735101/4520000000000000000000000000000 : ℝ)*base75 + (61148247664904899/4520000000000000000000000000000 : ℝ)*base78 + (66917258320224899/4520000000000000000000000000000 : ℝ)*base80 + (3951620420687/1130000000000000000000000000 : ℝ)*base81 + (6815277/500000000000000000000 : ℝ)*base89 + (6815277/500000000000000000000 : ℝ)*base91 + (6815277/500000000000000000000 : ℝ)*base93 + hcertificate_margin
theorem rectangle_w1123_s8 (p A d : ℝ) (hA : A ≤ 3) (hpa : (8315/2048 : ℝ) ≤ p) (hpb : p ≤ (2079/512 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (14910313/10000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (14039/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11327/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (11329/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (14037/100000 : ℝ)*pair X i i := by
  exact frame_interval_of_base (base_rectangle_w1123_s8 p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
theorem rectangle_block_w1123_b2 (p A d : ℝ) (hA : A ≤ 3) (hpa : (8315/2048 : ℝ) ≤ p) (hpb : p ≤ (2079/512 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (14910313/10000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (14081/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11287/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (11329/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (14037/100000 : ℝ)*pair X i i := by
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have h0 := rectangle_w1123_s6 p A d hA hpa hpb X hX hsign hratio hlower
  have h1 := rectangle_w1123_s7 p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h0 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h0 i h hih).1; nlinarith only [hh,hmain i])
  have h2 := rectangle_w1123_s8 p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h1 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h1 i h hih).1; nlinarith only [hh,hmain i])
  exact h2
end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem solution (p A d : ℝ) (hA : A ≤ 3) (hpa : (8315/2048 : ℝ) ≤ p) (hpb : p ≤ (2079/512 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (14910313/10000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (14081/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11287/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (11329/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (14037/100000 : ℝ)*pair X i i := by
  exact HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1123_b2 p A d hA hpa hpb X hX hsign hratio hlower

#print axioms solution
