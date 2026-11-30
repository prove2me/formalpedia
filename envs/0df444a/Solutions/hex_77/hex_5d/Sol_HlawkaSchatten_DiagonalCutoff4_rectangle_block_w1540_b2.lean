-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1540_b2
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-29T00:07:28.986511+00:00
-- url     : https://prove2.me/submissions/ab773929-7532-4206-987e-762695db3371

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
theorem support_rectangle_w1540_s6_0 (p : ℝ) (hpa : (4575/1024 : ℝ) ≤ p) (hpb : p ≤ (4577/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-228429061/1250000000 : ℝ)*x 0 + (678701609/1250000000 : ℝ)*x 1 + (521893069/1000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (228429061/1250000000 : ℝ)^4577 ≤ (22393848449/200000000000 : ℝ)^3553 := by
    have hnat : (228429061 : ℕ)^4577*200000000000^3553 ≤ 22393848449^3553*1250000000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      228429061 1250000000 22393848449 200000000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (678701609/1250000000 : ℝ)^4577 ≤ (45533114434387/100000000000000 : ℝ)^3553 := by
    have hnat : (678701609 : ℕ)^4577*100000000000000^3553 ≤ 45533114434387^3553*1250000000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      678701609 1250000000 45533114434387 100000000000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (521893069/1000000000 : ℝ)^4577 ≤ (21634980661207/50000000000000 : ℝ)^3553 := by
    have hnat : (521893069 : ℕ)^4577*50000000000000^3553 ≤ 21634980661207^3553*1000000000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      521893069 1000000000 21634980661207 50000000000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4577/1024 : ℝ)) 4577 3553 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-228429061/1250000000 : ℝ), (678701609/1250000000 : ℝ), (521893069/1000000000 : ℝ)] ![(22393848449/200000000000 : ℝ), (45533114434387/100000000000000 : ℝ), (21634980661207/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-228429061/1250000000 : ℝ)|^4577 ≤ (22393848449/200000000000 : ℝ)^3553
        have hw : |(-228429061/1250000000 : ℝ)|=(228429061/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(678701609/1250000000 : ℝ)|^4577 ≤ (45533114434387/100000000000000 : ℝ)^3553
        have hw : |(678701609/1250000000 : ℝ)|=(678701609/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(521893069/1000000000 : ℝ)|^4577 ≤ (21634980661207/50000000000000 : ℝ)^3553
        have hw : |(521893069/1000000000 : ℝ)|=(521893069/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1540_s6_1 (p : ℝ) (hpa : (4575/1024 : ℝ) ≤ p) (hpb : p ≤ (4577/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (1069998149/2000000000 : ℝ)*x 0 + (-387054821/2000000000 : ℝ)*x 1 + (5218930499/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1069998149/2000000000 : ℝ)^4577 ≤ (44674780998403/100000000000000 : ℝ)^3553 := by
    have hnat : (1069998149 : ℕ)^4577*100000000000000^3553 ≤ 44674780998403^3553*2000000000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1069998149 2000000000 44674780998403 100000000000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (387054821/2000000000 : ℝ)^4577 ≤ (12055259708703/100000000000000 : ℝ)^3553 := by
    have hnat : (387054821 : ℕ)^4577*100000000000000^3553 ≤ 12055259708703^3553*2000000000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      387054821 2000000000 12055259708703 100000000000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5218930499/10000000000 : ℝ)^4577 ≤ (43269959282443/100000000000000 : ℝ)^3553 := by
    have hnat : (5218930499 : ℕ)^4577*100000000000000^3553 ≤ 43269959282443^3553*10000000000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5218930499 10000000000 43269959282443 100000000000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4577/1024 : ℝ)) 4577 3553 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1069998149/2000000000 : ℝ), (-387054821/2000000000 : ℝ), (5218930499/10000000000 : ℝ)] ![(44674780998403/100000000000000 : ℝ), (12055259708703/100000000000000 : ℝ), (43269959282443/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1069998149/2000000000 : ℝ)|^4577 ≤ (44674780998403/100000000000000 : ℝ)^3553
        have hw : |(1069998149/2000000000 : ℝ)|=(1069998149/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-387054821/2000000000 : ℝ)|^4577 ≤ (12055259708703/100000000000000 : ℝ)^3553
        have hw : |(-387054821/2000000000 : ℝ)|=(387054821/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5218930499/10000000000 : ℝ)|^4577 ≤ (43269959282443/100000000000000 : ℝ)^3553
        have hw : |(5218930499/10000000000 : ℝ)|=(5218930499/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1540_s6_2 (p : ℝ) (hpa : (4575/1024 : ℝ) ≤ p) (hpb : p ≤ (4577/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5349990431/10000000000 : ℝ)*x 0 + (5218930843/10000000000 : ℝ)*x 1 + (-967637033/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5349990431/10000000000 : ℝ)^4577 ≤ (22337388810337/50000000000000 : ℝ)^3553 := by
    have hnat : (5349990431 : ℕ)^4577*50000000000000^3553 ≤ 22337388810337^3553*10000000000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5349990431 10000000000 22337388810337 50000000000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5218930843/10000000000 : ℝ)^4577 ≤ (43269962956527/100000000000000 : ℝ)^3553 := by
    have hnat : (5218930843 : ℕ)^4577*100000000000000^3553 ≤ 43269962956527^3553*10000000000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5218930843 10000000000 43269962956527 100000000000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (967637033/5000000000 : ℝ)^4577 ≤ (6027629697873/50000000000000 : ℝ)^3553 := by
    have hnat : (967637033 : ℕ)^4577*50000000000000^3553 ≤ 6027629697873^3553*5000000000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      967637033 5000000000 6027629697873 50000000000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4577/1024 : ℝ)) 4577 3553 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5349990431/10000000000 : ℝ), (5218930843/10000000000 : ℝ), (-967637033/5000000000 : ℝ)] ![(22337388810337/50000000000000 : ℝ), (43269962956527/100000000000000 : ℝ), (6027629697873/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5349990431/10000000000 : ℝ)|^4577 ≤ (22337388810337/50000000000000 : ℝ)^3553
        have hw : |(5349990431/10000000000 : ℝ)|=(5349990431/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5218930843/10000000000 : ℝ)|^4577 ≤ (43269962956527/100000000000000 : ℝ)^3553
        have hw : |(5218930843/10000000000 : ℝ)|=(5218930843/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-967637033/5000000000 : ℝ)|^4577 ≤ (6027629697873/50000000000000 : ℝ)^3553
        have hw : |(-967637033/5000000000 : ℝ)|=(967637033/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1540_s6_3 (p : ℝ) (hpa : (4575/1024 : ℝ) ≤ p) (hpb : p ≤ (4577/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (851381627/2000000000 : ℝ)*x 0 + (4019100943/10000000000 : ℝ)*x 1 + (1126570461/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (851381627/2000000000 : ℝ)^4577 ≤ (33281017653039/100000000000000 : ℝ)^3553 := by
    have hnat : (851381627 : ℕ)^4577*100000000000000^3553 ≤ 33281017653039^3553*2000000000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      851381627 2000000000 33281017653039 100000000000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4019100943/10000000000 : ℝ)^4577 ≤ (30905518702237/100000000000000 : ℝ)^3553 := by
    have hnat : (4019100943 : ℕ)^4577*100000000000000^3553 ≤ 30905518702237^3553*10000000000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4019100943 10000000000 30905518702237 100000000000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1126570461/2500000000 : ℝ)^4577 ≤ (35813463631183/100000000000000 : ℝ)^3553 := by
    have hnat : (1126570461 : ℕ)^4577*100000000000000^3553 ≤ 35813463631183^3553*2500000000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1126570461 2500000000 35813463631183 100000000000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4577/1024 : ℝ)) 4577 3553 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(851381627/2000000000 : ℝ), (4019100943/10000000000 : ℝ), (1126570461/2500000000 : ℝ)] ![(33281017653039/100000000000000 : ℝ), (30905518702237/100000000000000 : ℝ), (35813463631183/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(851381627/2000000000 : ℝ)|^4577 ≤ (33281017653039/100000000000000 : ℝ)^3553
        have hw : |(851381627/2000000000 : ℝ)|=(851381627/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4019100943/10000000000 : ℝ)|^4577 ≤ (30905518702237/100000000000000 : ℝ)^3553
        have hw : |(4019100943/10000000000 : ℝ)|=(4019100943/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1126570461/2500000000 : ℝ)|^4577 ≤ (35813463631183/100000000000000 : ℝ)^3553
        have hw : |(1126570461/2500000000 : ℝ)|=(1126570461/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1540_s6_4 (p : ℝ) (hpa : (4575/1024 : ℝ) ≤ p) (hpb : p ≤ (4577/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-1827460163/10000000000 : ℝ)*x 0 + (2610010647/5000000000 : ℝ)*x 1 + (339282147/625000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1827460163/10000000000 : ℝ)^4577 ≤ (5598571332127/50000000000000 : ℝ)^3553 := by
    have hnat : (1827460163 : ℕ)^4577*50000000000000^3553 ≤ 5598571332127^3553*10000000000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1827460163 10000000000 5598571332127 50000000000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2610010647/5000000000 : ℝ)^4577 ≤ (21640804922501/50000000000000 : ℝ)^3553 := by
    have hnat : (2610010647 : ℕ)^4577*50000000000000^3553 ≤ 21640804922501^3553*5000000000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2610010647 5000000000 21640804922501 50000000000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (339282147/625000000 : ℝ)^4577 ≤ (22760623736879/50000000000000 : ℝ)^3553 := by
    have hnat : (339282147 : ℕ)^4577*50000000000000^3553 ≤ 22760623736879^3553*625000000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      339282147 625000000 22760623736879 50000000000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4577/1024 : ℝ)) 4577 3553 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1827460163/10000000000 : ℝ), (2610010647/5000000000 : ℝ), (339282147/625000000 : ℝ)] ![(5598571332127/50000000000000 : ℝ), (21640804922501/50000000000000 : ℝ), (22760623736879/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1827460163/10000000000 : ℝ)|^4577 ≤ (5598571332127/50000000000000 : ℝ)^3553
        have hw : |(-1827460163/10000000000 : ℝ)|=(1827460163/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2610010647/5000000000 : ℝ)|^4577 ≤ (21640804922501/50000000000000 : ℝ)^3553
        have hw : |(2610010647/5000000000 : ℝ)|=(2610010647/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(339282147/625000000 : ℝ)|^4577 ≤ (22760623736879/50000000000000 : ℝ)^3553
        have hw : |(339282147/625000000 : ℝ)|=(339282147/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1540_s6_5 (p : ℝ) (hpa : (4575/1024 : ℝ) ≤ p) (hpb : p ≤ (4577/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5294462091/10000000000 : ℝ)*x 0 + (-1725690657/10000000000 : ℝ)*x 1 + (1357128563/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5294462091/10000000000 : ℝ)^4577 ≤ (11019587367979/25000000000000 : ℝ)^3553 := by
    have hnat : (5294462091 : ℕ)^4577*25000000000000^3553 ≤ 11019587367979^3553*10000000000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5294462091 10000000000 11019587367979 25000000000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1725690657/10000000000 : ℝ)^4577 ≤ (5200202058221/50000000000000 : ℝ)^3553 := by
    have hnat : (1725690657 : ℕ)^4577*50000000000000^3553 ≤ 5200202058221^3553*10000000000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1725690657 10000000000 5200202058221 50000000000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1357128563/2500000000 : ℝ)^4577 ≤ (22760623196761/50000000000000 : ℝ)^3553 := by
    have hnat : (1357128563 : ℕ)^4577*50000000000000^3553 ≤ 22760623196761^3553*2500000000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1357128563 2500000000 22760623196761 50000000000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4577/1024 : ℝ)) 4577 3553 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5294462091/10000000000 : ℝ), (-1725690657/10000000000 : ℝ), (1357128563/2500000000 : ℝ)] ![(11019587367979/25000000000000 : ℝ), (5200202058221/50000000000000 : ℝ), (22760623196761/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5294462091/10000000000 : ℝ)|^4577 ≤ (11019587367979/25000000000000 : ℝ)^3553
        have hw : |(5294462091/10000000000 : ℝ)|=(5294462091/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1725690657/10000000000 : ℝ)|^4577 ≤ (5200202058221/50000000000000 : ℝ)^3553
        have hw : |(-1725690657/10000000000 : ℝ)|=(1725690657/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1357128563/2500000000 : ℝ)|^4577 ≤ (22760623196761/50000000000000 : ℝ)^3553
        have hw : |(1357128563/2500000000 : ℝ)|=(1357128563/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1540_s6_6 (p : ℝ) (hpa : (4575/1024 : ℝ) ≤ p) (hpb : p ≤ (4577/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5294461989/10000000000 : ℝ)*x 0 + (5428514327/10000000000 : ℝ)*x 1 + (-345138139/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5294461989/10000000000 : ℝ)^4577 ≤ (44078348377987/100000000000000 : ℝ)^3553 := by
    have hnat : (5294461989 : ℕ)^4577*100000000000000^3553 ≤ 44078348377987^3553*10000000000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5294461989 10000000000 44078348377987 100000000000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5428514327/10000000000 : ℝ)^4577 ≤ (45521247203699/100000000000000 : ℝ)^3553 := by
    have hnat : (5428514327 : ℕ)^4577*100000000000000^3553 ≤ 45521247203699^3553*10000000000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5428514327 10000000000 45521247203699 100000000000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (345138139/2000000000 : ℝ)^4577 ≤ (5200202205733/50000000000000 : ℝ)^3553 := by
    have hnat : (345138139 : ℕ)^4577*50000000000000^3553 ≤ 5200202205733^3553*2000000000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      345138139 2000000000 5200202205733 50000000000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4577/1024 : ℝ)) 4577 3553 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5294461989/10000000000 : ℝ), (5428514327/10000000000 : ℝ), (-345138139/2000000000 : ℝ)] ![(44078348377987/100000000000000 : ℝ), (45521247203699/100000000000000 : ℝ), (5200202205733/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5294461989/10000000000 : ℝ)|^4577 ≤ (44078348377987/100000000000000 : ℝ)^3553
        have hw : |(5294461989/10000000000 : ℝ)|=(5294461989/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5428514327/10000000000 : ℝ)|^4577 ≤ (45521247203699/100000000000000 : ℝ)^3553
        have hw : |(5428514327/10000000000 : ℝ)|=(5428514327/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-345138139/2000000000 : ℝ)|^4577 ≤ (5200202205733/50000000000000 : ℝ)^3553
        have hw : |(-345138139/2000000000 : ℝ)|=(345138139/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1540_s6_7 (p : ℝ) (hpa : (4575/1024 : ℝ) ≤ p) (hpb : p ≤ (4577/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (4256972793/10000000000 : ℝ)*x 0 + (4503759873/10000000000 : ℝ)*x 1 + (2010820641/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4256972793/10000000000 : ℝ)^4577 ≤ (8320417212079/25000000000000 : ℝ)^3553 := by
    have hnat : (4256972793 : ℕ)^4577*25000000000000^3553 ≤ 8320417212079^3553*10000000000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4256972793 10000000000 8320417212079 25000000000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4503759873/10000000000 : ℝ)^4577 ≤ (17893822930341/50000000000000 : ℝ)^3553 := by
    have hnat : (4503759873 : ℕ)^4577*50000000000000^3553 ≤ 17893822930341^3553*10000000000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4503759873 10000000000 17893822930341 50000000000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2010820641/5000000000 : ℝ)^4577 ≤ (247445482189/800000000000 : ℝ)^3553 := by
    have hnat : (2010820641 : ℕ)^4577*800000000000^3553 ≤ 247445482189^3553*5000000000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2010820641 5000000000 247445482189 800000000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4577/1024 : ℝ)) 4577 3553 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4256972793/10000000000 : ℝ), (4503759873/10000000000 : ℝ), (2010820641/5000000000 : ℝ)] ![(8320417212079/25000000000000 : ℝ), (17893822930341/50000000000000 : ℝ), (247445482189/800000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4256972793/10000000000 : ℝ)|^4577 ≤ (8320417212079/25000000000000 : ℝ)^3553
        have hw : |(4256972793/10000000000 : ℝ)|=(4256972793/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4503759873/10000000000 : ℝ)|^4577 ≤ (17893822930341/50000000000000 : ℝ)^3553
        have hw : |(4503759873/10000000000 : ℝ)|=(4503759873/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2010820641/5000000000 : ℝ)|^4577 ≤ (247445482189/800000000000 : ℝ)^3553
        have hw : |(2010820641/5000000000 : ℝ)|=(2010820641/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1540_s6 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4575/1024 : ℝ) ≤ p) (hpb : p ≤ (4577/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (82809911/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (3097/20000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11019/100000 : ℝ)*pair X i i ≤ pair X i h) :
    (551/5000 : ℝ)*pair X 0 0 ≤ pair X 0 1 ∧ pair X 0 1 ≤ (3871/25000 : ℝ)*pair X 0 0 := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (3097/20000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (11019/100000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (3097/20000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (11019/100000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (3097/20000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (11019/100000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (3097/20000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (11019/100000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (3097/20000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (11019/100000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (3097/20000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (11019/100000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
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
  have hpowlo : (11019/100000 : ℝ) ^ (4575/1024 : ℝ) ≤ (262711021398871/5000000000000000000 : ℝ) := by
    have hpowers : (11019/100000 : ℝ)^4575 ≤ (262711021398871/5000000000000000000 : ℝ)^1024 := by
      have hnat : (11019 : ℕ)^4575*5000000000000000000^1024 ≤ 262711021398871^1024*100000^4575 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        11019 100000 262711021398871 5000000000000000000 4575 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (11019/100000 : ℝ)) (X := (262711021398871/5000000000000000000 : ℝ)) (by norm_num) (by norm_num) 4575 1024 (by norm_num) hpowers
    exact h
  have hpowhi : (3097/20000 : ℝ) ^ (4575/1024 : ℝ) ≤ (24027402335770847/100000000000000000000 : ℝ) := by
    have hpowers : (3097/20000 : ℝ)^4575 ≤ (24027402335770847/100000000000000000000 : ℝ)^1024 := by
      have hnat : (3097 : ℕ)^4575*100000000000000000000^1024 ≤ 24027402335770847^1024*20000^4575 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        3097 20000 24027402335770847 100000000000000000000 4575 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (3097/20000 : ℝ)) (X := (24027402335770847/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 4575 1024 (by norm_num) hpowers
    exact h
  have hcorner00 : (2500262711021398871/2500000000000000000 : ℝ) ≤ (2000047039145897/2000000000000000 : ℝ) ^ (4575/1024 : ℝ) := by
    have hpowers : (2500262711021398871/2500000000000000000 : ℝ)^1024 ≤ (2000047039145897/2000000000000000 : ℝ)^4575 := by
      have hnat : (2500262711021398871 : ℕ)^1024*2000000000000000^4575 ≤ 2000047039145897^4575*2500000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2500262711021398871 2500000000000000000 2000047039145897 2000000000000000 1024 4575 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2000047039145897/2000000000000000 : ℝ)) (X := (2500262711021398871/2500000000000000000 : ℝ)) (by norm_num) 4575 1024 (by norm_num) hpowers
    exact h
  have hcorner10 : (100029281622763748267/100000000000000000000 : ℝ) ≤ (10000655321856319/10000000000000000 : ℝ) ^ (4575/1024 : ℝ) := by
    have hpowers : (100029281622763748267/100000000000000000000 : ℝ)^1024 ≤ (10000655321856319/10000000000000000 : ℝ)^4575 := by
      have hnat : (100029281622763748267 : ℕ)^1024*10000000000000000^4575 ≤ 10000655321856319^4575*100000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        100029281622763748267 100000000000000000000 10000655321856319 10000000000000000 1024 4575 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10000655321856319/10000000000000000 : ℝ)) (X := (100029281622763748267/100000000000000000000 : ℝ)) (by norm_num) 4575 1024 (by norm_num) hpowers
    exact h
  have hcorner11 : (50024027402335770847/50000000000000000000 : ℝ) ≤ (10001075447983153/10000000000000000 : ℝ) ^ (4575/1024 : ℝ) := by
    have hpowers : (50024027402335770847/50000000000000000000 : ℝ)^1024 ≤ (10001075447983153/10000000000000000 : ℝ)^4575 := by
      have hnat : (50024027402335770847 : ℕ)^1024*10000000000000000^4575 ≤ 10001075447983153^4575*50000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50024027402335770847 50000000000000000000 10001075447983153 10000000000000000 1024 4575 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10001075447983153/10000000000000000 : ℝ)) (X := (50024027402335770847/50000000000000000000 : ℝ)) (by norm_num) 4575 1024 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(262711021398871/5000000000000000000 : ℝ) ≤ ((22325895822272356159/22330000000000000000 : ℝ)+2*(210063063417/223300000000000 : ℝ)*(11019/100000 : ℝ))^(4575/1024 : ℝ) := by
    rw [show (22325895822272356159/22330000000000000000 : ℝ)+2*(210063063417/223300000000000 : ℝ)*(11019/100000 : ℝ)=(2000047039145897/2000000000000000 : ℝ) by norm_num, show 1+2*(262711021398871/5000000000000000000 : ℝ)=(2500262711021398871/2500000000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(24027402335770847/100000000000000000000 : ℝ)+(262711021398871/5000000000000000000 : ℝ) ≤ ((22325895822272356159/22330000000000000000 : ℝ)+(210063063417/223300000000000 : ℝ)*((3097/20000 : ℝ)+(11019/100000 : ℝ)))^(4575/1024 : ℝ) := by
    rw [show (22325895822272356159/22330000000000000000 : ℝ)+(210063063417/223300000000000 : ℝ)*((3097/20000 : ℝ)+(11019/100000 : ℝ))=(10000655321856319/10000000000000000 : ℝ) by norm_num, show 1+(24027402335770847/100000000000000000000 : ℝ)+(262711021398871/5000000000000000000 : ℝ)=(100029281622763748267/100000000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(24027402335770847/100000000000000000000 : ℝ) ≤ ((22325895822272356159/22330000000000000000 : ℝ)+2*(210063063417/223300000000000 : ℝ)*(3097/20000 : ℝ))^(4575/1024 : ℝ) := by
    rw [show (22325895822272356159/22330000000000000000 : ℝ)+2*(210063063417/223300000000000 : ℝ)*(3097/20000 : ℝ)=(10001075447983153/10000000000000000 : ℝ) by norm_num, show 1+2*(24027402335770847/100000000000000000000 : ℝ)=(50024027402335770847/50000000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (22325895822272356159/22330000000000000000 : ℝ)*(X 1 0+X 2 0)+(210063063417/223300000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4575/1024 : ℝ)) (lo := (11019/100000 : ℝ)) (hi := (3097/20000 : ℝ)) (c := (22325895822272356159/22330000000000000000 : ℝ)) (alpha := (210063063417/223300000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (22325895822272356159/22330000000000000000 : ℝ)*(X 0 1+X 2 1)+(210063063417/223300000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4575/1024 : ℝ)) (lo := (11019/100000 : ℝ)) (hi := (3097/20000 : ℝ)) (c := (22325895822272356159/22330000000000000000 : ℝ)) (alpha := (210063063417/223300000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (22325895822272356159/22330000000000000000 : ℝ)*(X 0 2+X 1 2)+(210063063417/223300000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4575/1024 : ℝ)) (lo := (11019/100000 : ℝ)) (hi := (3097/20000 : ℝ)) (c := (22325895822272356159/22330000000000000000 : ℝ)) (alpha := (210063063417/223300000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-228429061/1250000000 : ℝ)*X 0 0+(678701609/1250000000 : ℝ)*X 0 1+(521893069/1000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1540_s6_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((1069998149/2000000000 : ℝ)*X 1 0+(-387054821/2000000000 : ℝ)*X 1 1+(5218930499/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1540_s6_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((5349990431/10000000000 : ℝ)*X 2 0+(5218930843/10000000000 : ℝ)*X 2 1+(-967637033/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1540_s6_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((851381627/2000000000 : ℝ)*X 0 0+(4019100943/10000000000 : ℝ)*X 0 1+(1126570461/2500000000 : ℝ)*X 0 2+(851381627/2000000000 : ℝ)*X 1 0+(4019100943/10000000000 : ℝ)*X 1 1+(1126570461/2500000000 : ℝ)*X 1 2+(851381627/2000000000 : ℝ)*X 2 0+(4019100943/10000000000 : ℝ)*X 2 1+(1126570461/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1540_s6_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-1827460163/10000000000 : ℝ)*X 0 0+(2610010647/5000000000 : ℝ)*X 0 1+(339282147/625000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1540_s6_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((5294462091/10000000000 : ℝ)*X 1 0+(-1725690657/10000000000 : ℝ)*X 1 1+(1357128563/2500000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1540_s6_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((5294461989/10000000000 : ℝ)*X 2 0+(5428514327/10000000000 : ℝ)*X 2 1+(-345138139/2000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1540_s6_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((4256972793/10000000000 : ℝ)*X 0 0+(4503759873/10000000000 : ℝ)*X 0 1+(2010820641/5000000000 : ℝ)*X 0 2+(4256972793/10000000000 : ℝ)*X 1 0+(4503759873/10000000000 : ℝ)*X 1 1+(2010820641/5000000000 : ℝ)*X 1 2+(4256972793/10000000000 : ℝ)*X 2 0+(4503759873/10000000000 : ℝ)*X 2 1+(2010820641/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1540_s6_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  simp only [pair0,Pi.add_apply]
  constructor
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (920536608842296531774287537/279125000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (477131331/50000000000000 : ℝ)*(base19) + (273719363/50000000000000 : ℝ)*(base23) + (23692391/100000000000000 : ℝ)*(upper2) + (95629423/100000000000000 : ℝ)*(upper3) + (46151141/50000000000000 : ℝ)*(upper4) + (849894183583219/25000000000000 : ℝ)*(major0) + (849894183583219/25000000000000 : ℝ)*(major1) + (849894183583219/25000000000000 : ℝ)*(major2) + (4746501673842273/100000000000000 : ℝ)*(sp0) + (1186628399990391/25000000000000 : ℝ)*(sp1) + (9493028013571/200000000000 : ℝ)*(sp2) + (82105272543359/4000000000000 : ℝ)*(sp3) + (12880381953/100000000000000 : ℝ)*(sp4) + (6990926319/100000000000000 : ℝ)*(sp7) + (1026319402255147/50000000000000 : ℝ)*(f.failure) + (2373257277112113/50000000000000 : ℝ)*(f.sum) + (269654706493/11165000000000000000000000000 : ℝ)*base66 + (437091594828495821/558250000000000000000000000000000 : ℝ)*base67 + (6691798606027004179/558250000000000000000000000000000 : ℝ)*base70 + (3935496221653004179/558250000000000000000000000000000 : ℝ)*base72 + (268844320191/348906250000000000000000000 : ℝ)*base73 + (3520831019440495821/558250000000000000000000000000000 : ℝ)*base75 + (4821310793456995821/558250000000000000000000000000000 : ℝ)*base77 + (2366776917816995821/558250000000000000000000000000000 : ℝ)*base79 + (28681141118639/5582500000000000000000000000 : ℝ)*base82 + (22361917/2500000000000000000000 : ℝ)*base89 + (22361917/2500000000000000000000 : ℝ)*base91 + (22361917/2500000000000000000000 : ℝ)*base93 + hcertificate_margin
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (3373891496145046362437689071/1116500000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (271040361/100000000000000 : ℝ)*(base19) + (41281557/20000000000000 : ℝ)*(base23) + (4152393/10000000000000 : ℝ)*(lower1) + (20896441/100000000000000 : ℝ)*(upper3) + (4571411/25000000000000 : ℝ)*(lower4) + (116761/500000000000 : ℝ)*(upper5) + (3435248629476677/100000000000000 : ℝ)*(major0) + (3435248629476677/100000000000000 : ℝ)*(major1) + (3435248629476677/100000000000000 : ℝ)*(major2) + (645190529/100000000000000 : ℝ)*(sp1) + (1199079983084821/25000000000000 : ℝ)*(sp4) + (4796319016108393/100000000000000 : ℝ)*(sp5) + (2398159862965749/50000000000000 : ℝ)*(sp6) + (1037088612942923/50000000000000 : ℝ)*(sp7) + (1037088612942923/50000000000000 : ℝ)*(f.failure) + (1199079983084821/25000000000000 : ℝ)*(f.sum) + (5743968622619/11165000000000000000000000000 : ℝ)*base65 + (7071135654876703643/2233000000000000000000000000000000 : ℝ)*base67 + (28492576921361296357/2233000000000000000000000000000000 : ℝ)*base70 + (18144348490359296357/2233000000000000000000000000000000 : ℝ)*base72 + (57178028394329/11165000000000000000000000000 : ℝ)*base73 + (2068357010551703643/2233000000000000000000000000000000 : ℝ)*base75 + (4673013464258703643/2233000000000000000000000000000000 : ℝ)*base77 + (10195418959326703643/2233000000000000000000000000000000 : ℝ)*base79 + (62934613427921/11165000000000000000000000000 : ℝ)*base82 + (1/100000000000000 : ℝ)*base86 + (1/100000000000000 : ℝ)*base88 + (23290147/2500000000000000000000 : ℝ)*base90 + (23290147/2500000000000000000000 : ℝ)*base92 + (23290147/2500000000000000000000 : ℝ)*base94 + hcertificate_margin
theorem rectangle_w1540_s6 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4575/1024 : ℝ) ≤ p) (hpb : p ≤ (4577/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (82809911/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (3097/20000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11019/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (551/5000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (3871/25000 : ℝ)*pair X i i := by
  exact frame_interval_of_base (base_rectangle_w1540_s6 p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 40000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle HlawkaSchatten.DiagonalCutoff6
theorem support_rectangle_w1540_box_0 (p : ℝ) (hpa : (4575/1024 : ℝ) ≤ p) (hpb : p ≤ (4577/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-323737081/2000000000 : ℝ)*x 0 + (5399810613/10000000000 : ℝ)*x 1 + (215992401/400000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (323737081/2000000000 : ℝ)^4577 ≤ (2394293708289/25000000000000 : ℝ)^3553 := by
    have hnat : (323737081 : ℕ)^4577*25000000000000^3553 ≤ 2394293708289^3553*2000000000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      323737081 2000000000 2394293708289 25000000000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5399810613/10000000000 : ℝ)^4577 ≤ (45211415749173/100000000000000 : ℝ)^3553 := by
    have hnat : (5399810613 : ℕ)^4577*100000000000000^3553 ≤ 45211415749173^3553*10000000000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5399810613 10000000000 45211415749173 100000000000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (215992401/400000000 : ℝ)^4577 ≤ (1130285235177/2500000000000 : ℝ)^3553 := by
    have hnat : (215992401 : ℕ)^4577*2500000000000^3553 ≤ 1130285235177^3553*400000000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      215992401 400000000 1130285235177 2500000000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4577/1024 : ℝ)) 4577 3553 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-323737081/2000000000 : ℝ), (5399810613/10000000000 : ℝ), (215992401/400000000 : ℝ)] ![(2394293708289/25000000000000 : ℝ), (45211415749173/100000000000000 : ℝ), (1130285235177/2500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-323737081/2000000000 : ℝ)|^4577 ≤ (2394293708289/25000000000000 : ℝ)^3553
        have hw : |(-323737081/2000000000 : ℝ)|=(323737081/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5399810613/10000000000 : ℝ)|^4577 ≤ (45211415749173/100000000000000 : ℝ)^3553
        have hw : |(5399810613/10000000000 : ℝ)|=(5399810613/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(215992401/400000000 : ℝ)|^4577 ≤ (1130285235177/2500000000000 : ℝ)^3553
        have hw : |(215992401/400000000 : ℝ)|=(215992401/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1540_box_1 (p : ℝ) (hpa : (4575/1024 : ℝ) ≤ p) (hpb : p ≤ (4577/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (2635523653/5000000000 : ℝ)*x 0 + (-1797495867/10000000000 : ℝ)*x 1 + (674976321/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2635523653/5000000000 : ℝ)^4577 ≤ (43827390801179/100000000000000 : ℝ)^3553 := by
    have hnat : (2635523653 : ℕ)^4577*100000000000000^3553 ≤ 43827390801179^3553*5000000000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2635523653 5000000000 43827390801179 100000000000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1797495867/10000000000 : ℝ)^4577 ≤ (2740298479751/25000000000000 : ℝ)^3553 := by
    have hnat : (1797495867 : ℕ)^4577*25000000000000^3553 ≤ 2740298479751^3553*10000000000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1797495867 10000000000 2740298479751 25000000000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (674976321/1250000000 : ℝ)^4577 ≤ (45211415263809/100000000000000 : ℝ)^3553 := by
    have hnat : (674976321 : ℕ)^4577*100000000000000^3553 ≤ 45211415263809^3553*1250000000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      674976321 1250000000 45211415263809 100000000000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4577/1024 : ℝ)) 4577 3553 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2635523653/5000000000 : ℝ), (-1797495867/10000000000 : ℝ), (674976321/1250000000 : ℝ)] ![(43827390801179/100000000000000 : ℝ), (2740298479751/25000000000000 : ℝ), (45211415263809/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2635523653/5000000000 : ℝ)|^4577 ≤ (43827390801179/100000000000000 : ℝ)^3553
        have hw : |(2635523653/5000000000 : ℝ)|=(2635523653/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1797495867/10000000000 : ℝ)|^4577 ≤ (2740298479751/25000000000000 : ℝ)^3553
        have hw : |(-1797495867/10000000000 : ℝ)|=(1797495867/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(674976321/1250000000 : ℝ)|^4577 ≤ (45211415263809/100000000000000 : ℝ)^3553
        have hw : |(674976321/1250000000 : ℝ)|=(674976321/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1540_box_2 (p : ℝ) (hpa : (4575/1024 : ℝ) ≤ p) (hpb : p ≤ (4577/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (164720241/312500000 : ℝ)*x 0 + (5399810203/10000000000 : ℝ)*x 1 + (-359499163/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (164720241/312500000 : ℝ)^4577 ≤ (43827395149889/100000000000000 : ℝ)^3553 := by
    have hnat : (164720241 : ℕ)^4577*100000000000000^3553 ≤ 43827395149889^3553*312500000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      164720241 312500000 43827395149889 100000000000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5399810203/10000000000 : ℝ)^4577 ≤ (9042282265393/20000000000000 : ℝ)^3553 := by
    have hnat : (5399810203 : ℕ)^4577*20000000000000^3553 ≤ 9042282265393^3553*10000000000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5399810203 10000000000 9042282265393 20000000000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (359499163/2000000000 : ℝ)^4577 ≤ (2740298377629/25000000000000 : ℝ)^3553 := by
    have hnat : (359499163 : ℕ)^4577*25000000000000^3553 ≤ 2740298377629^3553*2000000000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      359499163 2000000000 2740298377629 25000000000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4577/1024 : ℝ)) 4577 3553 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(164720241/312500000 : ℝ), (5399810203/10000000000 : ℝ), (-359499163/2000000000 : ℝ)] ![(43827395149889/100000000000000 : ℝ), (9042282265393/20000000000000 : ℝ), (2740298377629/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(164720241/312500000 : ℝ)|^4577 ≤ (43827395149889/100000000000000 : ℝ)^3553
        have hw : |(164720241/312500000 : ℝ)|=(164720241/312500000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5399810203/10000000000 : ℝ)|^4577 ≤ (9042282265393/20000000000000 : ℝ)^3553
        have hw : |(5399810203/10000000000 : ℝ)|=(5399810203/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-359499163/2000000000 : ℝ)|^4577 ≤ (2740298377629/25000000000000 : ℝ)^3553
        have hw : |(-359499163/2000000000 : ℝ)|=(359499163/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1540_box_3 (p : ℝ) (hpa : (4575/1024 : ℝ) ≤ p) (hpb : p ≤ (4577/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (111468967/250000000 : ℝ)*x 0 + (4162791093/10000000000 : ℝ)*x 1 + (416279121/1000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (111468967/250000000 : ℝ)^4577 ≤ (2207979022453/6250000000000 : ℝ)^3553 := by
    have hnat : (111468967 : ℕ)^4577*6250000000000^3553 ≤ 2207979022453^3553*250000000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      111468967 250000000 2207979022453 6250000000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4162791093/10000000000 : ℝ)^4577 ≤ (32336167230409/100000000000000 : ℝ)^3553 := by
    have hnat : (4162791093 : ℕ)^4577*100000000000000^3553 ≤ 32336167230409^3553*10000000000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4162791093 10000000000 32336167230409 100000000000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (416279121/1000000000 : ℝ)^4577 ≤ (3233616840119/10000000000000 : ℝ)^3553 := by
    have hnat : (416279121 : ℕ)^4577*10000000000000^3553 ≤ 3233616840119^3553*1000000000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      416279121 1000000000 3233616840119 10000000000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4577/1024 : ℝ)) 4577 3553 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(111468967/250000000 : ℝ), (4162791093/10000000000 : ℝ), (416279121/1000000000 : ℝ)] ![(2207979022453/6250000000000 : ℝ), (32336167230409/100000000000000 : ℝ), (3233616840119/10000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(111468967/250000000 : ℝ)|^4577 ≤ (2207979022453/6250000000000 : ℝ)^3553
        have hw : |(111468967/250000000 : ℝ)|=(111468967/250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4162791093/10000000000 : ℝ)|^4577 ≤ (32336167230409/100000000000000 : ℝ)^3553
        have hw : |(4162791093/10000000000 : ℝ)|=(4162791093/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(416279121/1000000000 : ℝ)|^4577 ≤ (3233616840119/10000000000000 : ℝ)^3553
        have hw : |(416279121/1000000000 : ℝ)|=(416279121/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1540_box_4 (p : ℝ) (hpa : (4575/1024 : ℝ) ≤ p) (hpb : p ≤ (4577/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-2041595999/10000000000 : ℝ)*x 0 + (327776541/625000000 : ℝ)*x 1 + (5244425323/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2041595999/10000000000 : ℝ)^4577 ≤ (2583022366259/20000000000000 : ℝ)^3553 := by
    have hnat : (2041595999 : ℕ)^4577*20000000000000^3553 ≤ 2583022366259^3553*10000000000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2041595999 10000000000 2583022366259 20000000000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (327776541/625000000 : ℝ)^4577 ≤ (10885610127823/25000000000000 : ℝ)^3553 := by
    have hnat : (327776541 : ℕ)^4577*25000000000000^3553 ≤ 10885610127823^3553*625000000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      327776541 625000000 10885610127823 25000000000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5244425323/10000000000 : ℝ)^4577 ≤ (43542447645183/100000000000000 : ℝ)^3553 := by
    have hnat : (5244425323 : ℕ)^4577*100000000000000^3553 ≤ 43542447645183^3553*10000000000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5244425323 10000000000 43542447645183 100000000000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4577/1024 : ℝ)) 4577 3553 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-2041595999/10000000000 : ℝ), (327776541/625000000 : ℝ), (5244425323/10000000000 : ℝ)] ![(2583022366259/20000000000000 : ℝ), (10885610127823/25000000000000 : ℝ), (43542447645183/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-2041595999/10000000000 : ℝ)|^4577 ≤ (2583022366259/20000000000000 : ℝ)^3553
        have hw : |(-2041595999/10000000000 : ℝ)|=(2041595999/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(327776541/625000000 : ℝ)|^4577 ≤ (10885610127823/25000000000000 : ℝ)^3553
        have hw : |(327776541/625000000 : ℝ)|=(327776541/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5244425323/10000000000 : ℝ)|^4577 ≤ (43542447645183/100000000000000 : ℝ)^3553
        have hw : |(5244425323/10000000000 : ℝ)|=(5244425323/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1540_box_5 (p : ℝ) (hpa : (4575/1024 : ℝ) ≤ p) (hpb : p ≤ (4577/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (672374839/1250000000 : ℝ)*x 0 + (-1861997633/10000000000 : ℝ)*x 1 + (5244425179/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (672374839/1250000000 : ℝ)^4577 ≤ (22493533012871/50000000000000 : ℝ)^3553 := by
    have hnat : (672374839 : ℕ)^4577*50000000000000^3553 ≤ 22493533012871^3553*1250000000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      672374839 1250000000 22493533012871 50000000000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1861997633/10000000000 : ℝ)^4577 ≤ (2294097571071/20000000000000 : ℝ)^3553 := by
    have hnat : (1861997633 : ℕ)^4577*20000000000000^3553 ≤ 2294097571071^3553*10000000000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1861997633 10000000000 2294097571071 20000000000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5244425179/10000000000 : ℝ)^4577 ≤ (5442805763129/12500000000000 : ℝ)^3553 := by
    have hnat : (5244425179 : ℕ)^4577*12500000000000^3553 ≤ 5442805763129^3553*10000000000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5244425179 10000000000 5442805763129 12500000000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4577/1024 : ℝ)) 4577 3553 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(672374839/1250000000 : ℝ), (-1861997633/10000000000 : ℝ), (5244425179/10000000000 : ℝ)] ![(22493533012871/50000000000000 : ℝ), (2294097571071/20000000000000 : ℝ), (5442805763129/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(672374839/1250000000 : ℝ)|^4577 ≤ (22493533012871/50000000000000 : ℝ)^3553
        have hw : |(672374839/1250000000 : ℝ)|=(672374839/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1861997633/10000000000 : ℝ)|^4577 ≤ (2294097571071/20000000000000 : ℝ)^3553
        have hw : |(-1861997633/10000000000 : ℝ)|=(1861997633/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5244425179/10000000000 : ℝ)|^4577 ≤ (5442805763129/12500000000000 : ℝ)^3553
        have hw : |(5244425179/10000000000 : ℝ)|=(5244425179/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1540_box_6 (p : ℝ) (hpa : (4575/1024 : ℝ) ≤ p) (hpb : p ≤ (4577/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (268949949/500000000 : ℝ)*x 0 + (65555313/125000000 : ℝ)*x 1 + (-116374841/625000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (268949949/500000000 : ℝ)^4577 ≤ (2249353445657/5000000000000 : ℝ)^3553 := by
    have hnat : (268949949 : ℕ)^4577*5000000000000^3553 ≤ 2249353445657^3553*500000000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      268949949 500000000 2249353445657 5000000000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (65555313/125000000 : ℝ)^4577 ≤ (43542444618359/100000000000000 : ℝ)^3553 := by
    have hnat : (65555313 : ℕ)^4577*100000000000000^3553 ≤ 43542444618359^3553*125000000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      65555313 125000000 43542444618359 100000000000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (116374841/625000000 : ℝ)^4577 ≤ (5735243225363/50000000000000 : ℝ)^3553 := by
    have hnat : (116374841 : ℕ)^4577*50000000000000^3553 ≤ 5735243225363^3553*625000000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      116374841 625000000 5735243225363 50000000000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4577/1024 : ℝ)) 4577 3553 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(268949949/500000000 : ℝ), (65555313/125000000 : ℝ), (-116374841/625000000 : ℝ)] ![(2249353445657/5000000000000 : ℝ), (43542444618359/100000000000000 : ℝ), (5735243225363/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(268949949/500000000 : ℝ)|^4577 ≤ (2249353445657/5000000000000 : ℝ)^3553
        have hw : |(268949949/500000000 : ℝ)|=(268949949/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(65555313/125000000 : ℝ)|^4577 ≤ (43542444618359/100000000000000 : ℝ)^3553
        have hw : |(65555313/125000000 : ℝ)|=(65555313/125000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-116374841/625000000 : ℝ)|^4577 ≤ (5735243225363/50000000000000 : ℝ)^3553
        have hw : |(-116374841/625000000 : ℝ)|=(116374841/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1540_box_7 (p : ℝ) (hpa : (4575/1024 : ℝ) ≤ p) (hpb : p ≤ (4577/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (4052506553/10000000000 : ℝ)*x 0 + (34107707/78125000 : ℝ)*x 1 + (4365786311/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4052506553/10000000000 : ℝ)^4577 ≤ (31236826057259/100000000000000 : ℝ)^3553 := by
    have hnat : (4052506553 : ℕ)^4577*100000000000000^3553 ≤ 31236826057259^3553*10000000000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4052506553 10000000000 31236826057259 100000000000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (34107707/78125000 : ℝ)^4577 ≤ (34381587904033/100000000000000 : ℝ)^3553 := by
    have hnat : (34107707 : ℕ)^4577*100000000000000^3553 ≤ 34381587904033^3553*78125000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      34107707 78125000 34381587904033 100000000000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4365786311/10000000000 : ℝ)^4577 ≤ (1719079301361/5000000000000 : ℝ)^3553 := by
    have hnat : (4365786311 : ℕ)^4577*5000000000000^3553 ≤ 1719079301361^3553*10000000000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4365786311 10000000000 1719079301361 5000000000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4577/1024 : ℝ)) 4577 3553 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4052506553/10000000000 : ℝ), (34107707/78125000 : ℝ), (4365786311/10000000000 : ℝ)] ![(31236826057259/100000000000000 : ℝ), (34381587904033/100000000000000 : ℝ), (1719079301361/5000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4052506553/10000000000 : ℝ)|^4577 ≤ (31236826057259/100000000000000 : ℝ)^3553
        have hw : |(4052506553/10000000000 : ℝ)|=(4052506553/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(34107707/78125000 : ℝ)|^4577 ≤ (34381587904033/100000000000000 : ℝ)^3553
        have hw : |(34107707/78125000 : ℝ)|=(34107707/78125000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4365786311/10000000000 : ℝ)|^4577 ≤ (1719079301361/5000000000000 : ℝ)^3553
        have hw : |(4365786311/10000000000 : ℝ)|=(4365786311/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1540_box_8 (p : ℝ) (hpa : (4575/1024 : ℝ) ≤ p) (hpb : p ≤ (4577/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-976042837/5000000000 : ℝ)*x 0 + (513526637/1000000000 : ℝ)*x 1 + (67752217/125000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (976042837/5000000000 : ℝ)^4577 ≤ (12190333235497/100000000000000 : ℝ)^3553 := by
    have hnat : (976042837 : ℕ)^4577*100000000000000^3553 ≤ 12190333235497^3553*5000000000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      976042837 5000000000 12190333235497 100000000000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (513526637/1000000000 : ℝ)^4577 ≤ (2118922928707/5000000000000 : ℝ)^3553 := by
    have hnat : (513526637 : ℕ)^4577*5000000000000^3553 ≤ 2118922928707^3553*1000000000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      513526637 1000000000 2118922928707 5000000000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (67752217/125000000 : ℝ)^4577 ≤ (45431208176963/100000000000000 : ℝ)^3553 := by
    have hnat : (67752217 : ℕ)^4577*100000000000000^3553 ≤ 45431208176963^3553*125000000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      67752217 125000000 45431208176963 100000000000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4577/1024 : ℝ)) 4577 3553 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-976042837/5000000000 : ℝ), (513526637/1000000000 : ℝ), (67752217/125000000 : ℝ)] ![(12190333235497/100000000000000 : ℝ), (2118922928707/5000000000000 : ℝ), (45431208176963/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-976042837/5000000000 : ℝ)|^4577 ≤ (12190333235497/100000000000000 : ℝ)^3553
        have hw : |(-976042837/5000000000 : ℝ)|=(976042837/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(513526637/1000000000 : ℝ)|^4577 ≤ (2118922928707/5000000000000 : ℝ)^3553
        have hw : |(513526637/1000000000 : ℝ)|=(513526637/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(67752217/125000000 : ℝ)|^4577 ≤ (45431208176963/100000000000000 : ℝ)^3553
        have hw : |(67752217/125000000 : ℝ)|=(67752217/125000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1540_box_9 (p : ℝ) (hpa : (4575/1024 : ℝ) ≤ p) (hpb : p ≤ (4577/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (2628446713/5000000000 : ℝ)*x 0 + (-894401277/5000000000 : ℝ)*x 1 + (1084035381/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2628446713/5000000000 : ℝ)^4577 ≤ (8735169152199/20000000000000 : ℝ)^3553 := by
    have hnat : (2628446713 : ℕ)^4577*20000000000000^3553 ≤ 8735169152199^3553*5000000000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2628446713 5000000000 8735169152199 20000000000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (894401277/5000000000 : ℝ)^4577 ≤ (10892950959397/100000000000000 : ℝ)^3553 := by
    have hnat : (894401277 : ℕ)^4577*100000000000000^3553 ≤ 10892950959397^3553*5000000000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      894401277 5000000000 10892950959397 100000000000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1084035381/2000000000 : ℝ)^4577 ≤ (709862551001/1562500000000 : ℝ)^3553 := by
    have hnat : (1084035381 : ℕ)^4577*1562500000000^3553 ≤ 709862551001^3553*2000000000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1084035381 2000000000 709862551001 1562500000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4577/1024 : ℝ)) 4577 3553 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2628446713/5000000000 : ℝ), (-894401277/5000000000 : ℝ), (1084035381/2000000000 : ℝ)] ![(8735169152199/20000000000000 : ℝ), (10892950959397/100000000000000 : ℝ), (709862551001/1562500000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2628446713/5000000000 : ℝ)|^4577 ≤ (8735169152199/20000000000000 : ℝ)^3553
        have hw : |(2628446713/5000000000 : ℝ)|=(2628446713/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-894401277/5000000000 : ℝ)|^4577 ≤ (10892950959397/100000000000000 : ℝ)^3553
        have hw : |(-894401277/5000000000 : ℝ)|=(894401277/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1084035381/2000000000 : ℝ)|^4577 ≤ (709862551001/1562500000000 : ℝ)^3553
        have hw : |(1084035381/2000000000 : ℝ)|=(1084035381/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1540_box_10 (p : ℝ) (hpa : (4575/1024 : ℝ) ≤ p) (hpb : p ≤ (4577/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5256893577/10000000000 : ℝ)*x 0 + (5420177181/10000000000 : ℝ)*x 1 + (-111800123/625000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5256893577/10000000000 : ℝ)^4577 ≤ (43675847377119/100000000000000 : ℝ)^3553 := by
    have hnat : (5256893577 : ℕ)^4577*100000000000000^3553 ≤ 43675847377119^3553*10000000000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5256893577 10000000000 43675847377119 100000000000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5420177181/10000000000 : ℝ)^4577 ≤ (11357801561049/25000000000000 : ℝ)^3553 := by
    have hnat : (5420177181 : ℕ)^4577*25000000000000^3553 ≤ 11357801561049^3553*10000000000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5420177181 10000000000 11357801561049 25000000000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (111800123/625000000 : ℝ)^4577 ≤ (5446473181241/50000000000000 : ℝ)^3553 := by
    have hnat : (111800123 : ℕ)^4577*50000000000000^3553 ≤ 5446473181241^3553*625000000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      111800123 625000000 5446473181241 50000000000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4577/1024 : ℝ)) 4577 3553 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5256893577/10000000000 : ℝ), (5420177181/10000000000 : ℝ), (-111800123/625000000 : ℝ)] ![(43675847377119/100000000000000 : ℝ), (11357801561049/25000000000000 : ℝ), (5446473181241/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5256893577/10000000000 : ℝ)|^4577 ≤ (43675847377119/100000000000000 : ℝ)^3553
        have hw : |(5256893577/10000000000 : ℝ)|=(5256893577/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5420177181/10000000000 : ℝ)|^4577 ≤ (11357801561049/25000000000000 : ℝ)^3553
        have hw : |(5420177181/10000000000 : ℝ)|=(5420177181/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-111800123/625000000 : ℝ)|^4577 ≤ (5446473181241/50000000000000 : ℝ)^3553
        have hw : |(-111800123/625000000 : ℝ)|=(111800123/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1540_box_11 (p : ℝ) (hpa : (4575/1024 : ℝ) ≤ p) (hpb : p ≤ (4577/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (4510859279/10000000000 : ℝ)*x 0 + (258509427/625000000 : ℝ)*x 1 + (1034037699/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4510859279/10000000000 : ℝ)^4577 ≤ (35860334112839/100000000000000 : ℝ)^3553 := by
    have hnat : (4510859279 : ℕ)^4577*100000000000000^3553 ≤ 35860334112839^3553*10000000000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4510859279 10000000000 35860334112839 100000000000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (258509427/625000000 : ℝ)^4577 ≤ (16034916557121/50000000000000 : ℝ)^3553 := by
    have hnat : (258509427 : ℕ)^4577*50000000000000^3553 ≤ 16034916557121^3553*625000000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      258509427 625000000 16034916557121 50000000000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1034037699/2500000000 : ℝ)^4577 ≤ (8017458188667/25000000000000 : ℝ)^3553 := by
    have hnat : (1034037699 : ℕ)^4577*25000000000000^3553 ≤ 8017458188667^3553*2500000000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1034037699 2500000000 8017458188667 25000000000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4577/1024 : ℝ)) 4577 3553 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4510859279/10000000000 : ℝ), (258509427/625000000 : ℝ), (1034037699/2500000000 : ℝ)] ![(35860334112839/100000000000000 : ℝ), (16034916557121/50000000000000 : ℝ), (8017458188667/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4510859279/10000000000 : ℝ)|^4577 ≤ (35860334112839/100000000000000 : ℝ)^3553
        have hw : |(4510859279/10000000000 : ℝ)|=(4510859279/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(258509427/625000000 : ℝ)|^4577 ≤ (16034916557121/50000000000000 : ℝ)^3553
        have hw : |(258509427/625000000 : ℝ)|=(258509427/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1034037699/2500000000 : ℝ)|^4577 ≤ (8017458188667/25000000000000 : ℝ)^3553
        have hw : |(1034037699/2500000000 : ℝ)|=(1034037699/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1540_box_12 (p : ℝ) (hpa : (4575/1024 : ℝ) ≤ p) (hpb : p ≤ (4577/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-341599857/2000000000 : ℝ)*x 0 + (1376387811/2500000000 : ℝ)*x 1 + (1045876429/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (341599857/2000000000 : ℝ)^4577 ≤ (2565813920697/25000000000000 : ℝ)^3553 := by
    have hnat : (341599857 : ℕ)^4577*25000000000000^3553 ≤ 2565813920697^3553*2000000000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      341599857 2000000000 2565813920697 25000000000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1376387811/2500000000 : ℝ)^4577 ≤ (1158878106319/2500000000000 : ℝ)^3553 := by
    have hnat : (1376387811 : ℕ)^4577*2500000000000^3553 ≤ 1158878106319^3553*2500000000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1376387811 2500000000 1158878106319 2500000000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1045876429/2000000000 : ℝ)^4577 ≤ (43381620053957/100000000000000 : ℝ)^3553 := by
    have hnat : (1045876429 : ℕ)^4577*100000000000000^3553 ≤ 43381620053957^3553*2000000000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1045876429 2000000000 43381620053957 100000000000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4577/1024 : ℝ)) 4577 3553 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-341599857/2000000000 : ℝ), (1376387811/2500000000 : ℝ), (1045876429/2000000000 : ℝ)] ![(2565813920697/25000000000000 : ℝ), (1158878106319/2500000000000 : ℝ), (43381620053957/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-341599857/2000000000 : ℝ)|^4577 ≤ (2565813920697/25000000000000 : ℝ)^3553
        have hw : |(-341599857/2000000000 : ℝ)|=(341599857/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1376387811/2500000000 : ℝ)|^4577 ≤ (1158878106319/2500000000000 : ℝ)^3553
        have hw : |(1376387811/2500000000 : ℝ)|=(1376387811/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1045876429/2000000000 : ℝ)|^4577 ≤ (43381620053957/100000000000000 : ℝ)^3553
        have hw : |(1045876429/2000000000 : ℝ)|=(1045876429/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1540_box_13 (p : ℝ) (hpa : (4575/1024 : ℝ) ≤ p) (hpb : p ≤ (4577/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5389450411/10000000000 : ℝ)*x 0 + (-93403377/500000000 : ℝ)*x 1 + (5229381893/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5389450411/10000000000 : ℝ)^4577 ≤ (45099702840033/100000000000000 : ℝ)^3553 := by
    have hnat : (5389450411 : ℕ)^4577*100000000000000^3553 ≤ 45099702840033^3553*10000000000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5389450411 10000000000 45099702840033 100000000000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (93403377/500000000 : ℝ)^4577 ≤ (11518679785029/100000000000000 : ℝ)^3553 := by
    have hnat : (93403377 : ℕ)^4577*100000000000000^3553 ≤ 11518679785029^3553*500000000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      93403377 500000000 11518679785029 100000000000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5229381893/10000000000 : ℝ)^4577 ≤ (10845404340231/25000000000000 : ℝ)^3553 := by
    have hnat : (5229381893 : ℕ)^4577*25000000000000^3553 ≤ 10845404340231^3553*10000000000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5229381893 10000000000 10845404340231 25000000000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4577/1024 : ℝ)) 4577 3553 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5389450411/10000000000 : ℝ), (-93403377/500000000 : ℝ), (5229381893/10000000000 : ℝ)] ![(45099702840033/100000000000000 : ℝ), (11518679785029/100000000000000 : ℝ), (10845404340231/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5389450411/10000000000 : ℝ)|^4577 ≤ (45099702840033/100000000000000 : ℝ)^3553
        have hw : |(5389450411/10000000000 : ℝ)|=(5389450411/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-93403377/500000000 : ℝ)|^4577 ≤ (11518679785029/100000000000000 : ℝ)^3553
        have hw : |(-93403377/500000000 : ℝ)|=(93403377/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5229381893/10000000000 : ℝ)|^4577 ≤ (10845404340231/25000000000000 : ℝ)^3553
        have hw : |(5229381893/10000000000 : ℝ)|=(5229381893/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1540_box_14 (p : ℝ) (hpa : (4575/1024 : ℝ) ≤ p) (hpb : p ≤ (4577/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (538945021/1000000000 : ℝ)*x 0 + (5229382001/10000000000 : ℝ)*x 1 + (-934033833/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (538945021/1000000000 : ℝ)^4577 ≤ (5637462584159/12500000000000 : ℝ)^3553 := by
    have hnat : (538945021 : ℕ)^4577*12500000000000^3553 ≤ 5637462584159^3553*1000000000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      538945021 1000000000 5637462584159 12500000000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5229382001/10000000000 : ℝ)^4577 ≤ (43381618515081/100000000000000 : ℝ)^3553 := by
    have hnat : (5229382001 : ℕ)^4577*100000000000000^3553 ≤ 43381618515081^3553*10000000000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5229382001 10000000000 43381618515081 100000000000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (934033833/5000000000 : ℝ)^4577 ≤ (11518680785873/100000000000000 : ℝ)^3553 := by
    have hnat : (934033833 : ℕ)^4577*100000000000000^3553 ≤ 11518680785873^3553*5000000000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      934033833 5000000000 11518680785873 100000000000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4577/1024 : ℝ)) 4577 3553 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(538945021/1000000000 : ℝ), (5229382001/10000000000 : ℝ), (-934033833/5000000000 : ℝ)] ![(5637462584159/12500000000000 : ℝ), (43381618515081/100000000000000 : ℝ), (11518680785873/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(538945021/1000000000 : ℝ)|^4577 ≤ (5637462584159/12500000000000 : ℝ)^3553
        have hw : |(538945021/1000000000 : ℝ)|=(538945021/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5229382001/10000000000 : ℝ)|^4577 ≤ (43381618515081/100000000000000 : ℝ)^3553
        have hw : |(5229382001/10000000000 : ℝ)|=(5229382001/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-934033833/5000000000 : ℝ)|^4577 ≤ (11518680785873/100000000000000 : ℝ)^3553
        have hw : |(-934033833/5000000000 : ℝ)|=(934033833/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1540_box_15 (p : ℝ) (hpa : (4575/1024 : ℝ) ≤ p) (hpb : p ≤ (4577/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (401231427/1000000000 : ℝ)*x 0 + (4385414977/10000000000 : ℝ)*x 1 + (877082997/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (401231427/1000000000 : ℝ)^4577 ≤ (1927394195977/6250000000000 : ℝ)^3553 := by
    have hnat : (401231427 : ℕ)^4577*6250000000000^3553 ≤ 1927394195977^3553*1000000000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      401231427 1000000000 1927394195977 6250000000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4385414977/10000000000 : ℝ)^4577 ≤ (34580846385969/100000000000000 : ℝ)^3553 := by
    have hnat : (4385414977 : ℕ)^4577*100000000000000^3553 ≤ 34580846385969^3553*10000000000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4385414977 10000000000 34580846385969 100000000000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (877082997/2000000000 : ℝ)^4577 ≤ (17290423233617/50000000000000 : ℝ)^3553 := by
    have hnat : (877082997 : ℕ)^4577*50000000000000^3553 ≤ 17290423233617^3553*2000000000^4577 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      877082997 2000000000 17290423233617 50000000000000 4577 3553 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4577/1024 : ℝ)) 4577 3553 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(401231427/1000000000 : ℝ), (4385414977/10000000000 : ℝ), (877082997/2000000000 : ℝ)] ![(1927394195977/6250000000000 : ℝ), (34580846385969/100000000000000 : ℝ), (17290423233617/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(401231427/1000000000 : ℝ)|^4577 ≤ (1927394195977/6250000000000 : ℝ)^3553
        have hw : |(401231427/1000000000 : ℝ)|=(401231427/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4385414977/10000000000 : ℝ)|^4577 ≤ (34580846385969/100000000000000 : ℝ)^3553
        have hw : |(4385414977/10000000000 : ℝ)|=(4385414977/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(877082997/2000000000 : ℝ)|^4577 ≤ (17290423233617/50000000000000 : ℝ)^3553
        have hw : |(877082997/2000000000 : ℝ)|=(877082997/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1540_box (p A d : ℝ) (hA : A ≤ 3) (hpa : (4575/1024 : ℝ) ≤ p) (hpb : p ≤ (4577/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (82809911/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (3871/25000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (551/5000 : ℝ)*pair X i i ≤ pair X i h) :
    -(63779/100000 : ℝ) ≤ X 0 0 ∧ X 0 0 ≤ -(1469/2500 : ℝ) ∧ (16123/20000 : ℝ) ≤ X 0 1 ∧ X 0 1 ≤ (4309/5000 : ℝ) := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (3871/25000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (551/5000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (3871/25000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (551/5000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (3871/25000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (551/5000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (3871/25000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (551/5000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (3871/25000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (551/5000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (3871/25000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (551/5000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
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
  have hpowlo : (551/5000 : ℝ) ^ (4575/1024 : ℝ) ≤ (1051270228813157/20000000000000000000 : ℝ) := by
    have hpowers : (551/5000 : ℝ)^4575 ≤ (1051270228813157/20000000000000000000 : ℝ)^1024 := by
      have hnat : (551 : ℕ)^4575*20000000000000000000^1024 ≤ 1051270228813157^1024*5000^4575 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        551 5000 1051270228813157 20000000000000000000 4575 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (551/5000 : ℝ)) (X := (1051270228813157/20000000000000000000 : ℝ)) (by norm_num) (by norm_num) 4575 1024 (by norm_num) hpowers
    exact h
  have hpowhi : (3871/25000 : ℝ) ^ (4575/1024 : ℝ) ≤ (4804094132372339/20000000000000000000 : ℝ) := by
    have hpowers : (3871/25000 : ℝ)^4575 ≤ (4804094132372339/20000000000000000000 : ℝ)^1024 := by
      have hnat : (3871 : ℕ)^4575*20000000000000000000^1024 ≤ 4804094132372339^1024*25000^4575 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        3871 25000 4804094132372339 20000000000000000000 4575 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (3871/25000 : ℝ)) (X := (4804094132372339/20000000000000000000 : ℝ)) (by norm_num) (by norm_num) 4575 1024 (by norm_num) hpowers
    exact h
  have hcorner00 : (10001051270228813157/10000000000000000000 : ℝ) ≤ (2500058822775817/2500000000000000 : ℝ) ^ (4575/1024 : ℝ) := by
    have hpowers : (10001051270228813157/10000000000000000000 : ℝ)^1024 ≤ (2500058822775817/2500000000000000 : ℝ)^4575 := by
      have hnat : (10001051270228813157 : ℕ)^1024*2500000000000000^4575 ≤ 2500058822775817^4575*10000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        10001051270228813157 10000000000000000000 2500058822775817 2500000000000000 1024 4575 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2500058822775817/2500000000000000 : ℝ)) (X := (10001051270228813157/10000000000000000000 : ℝ)) (by norm_num) 4575 1024 (by norm_num) hpowers
    exact h
  have hcorner10 : (2500731920545148187/2500000000000000000 : ℝ) ≤ (10000655214423229/10000000000000000 : ℝ) ^ (4575/1024 : ℝ) := by
    have hpowers : (2500731920545148187/2500000000000000000 : ℝ)^1024 ≤ (10000655214423229/10000000000000000 : ℝ)^4575 := by
      have hnat : (2500731920545148187 : ℕ)^1024*10000000000000000^4575 ≤ 10000655214423229^4575*2500000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2500731920545148187 2500000000000000000 10000655214423229 10000000000000000 1024 4575 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10000655214423229/10000000000000000 : ℝ)) (X := (2500731920545148187/2500000000000000000 : ℝ)) (by norm_num) 4575 1024 (by norm_num) hpowers
    exact h
  have hcorner11 : (10004804094132372339/10000000000000000000 : ℝ) ≤ (1000107513774319/1000000000000000 : ℝ) ^ (4575/1024 : ℝ) := by
    have hpowers : (10004804094132372339/10000000000000000000 : ℝ)^1024 ≤ (1000107513774319/1000000000000000 : ℝ)^4575 := by
      have hnat : (10004804094132372339 : ℕ)^1024*1000000000000000^4575 ≤ 1000107513774319^4575*10000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        10004804094132372339 10000000000000000000 1000107513774319 1000000000000000 1024 4575 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (1000107513774319/1000000000000000 : ℝ)) (X := (10004804094132372339/10000000000000000000 : ℝ)) (by norm_num) 4575 1024 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(1051270228813157/20000000000000000000 : ℝ) ≤ ((1859658134563043663/1860000000000000000 : ℝ)+2*(139974439987/148800000000000 : ℝ)*(551/5000 : ℝ))^(4575/1024 : ℝ) := by
    rw [show (1859658134563043663/1860000000000000000 : ℝ)+2*(139974439987/148800000000000 : ℝ)*(551/5000 : ℝ)=(2500058822775817/2500000000000000 : ℝ) by norm_num, show 1+2*(1051270228813157/20000000000000000000 : ℝ)=(10001051270228813157/10000000000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(4804094132372339/20000000000000000000 : ℝ)+(1051270228813157/20000000000000000000 : ℝ) ≤ ((1859658134563043663/1860000000000000000 : ℝ)+(139974439987/148800000000000 : ℝ)*((3871/25000 : ℝ)+(551/5000 : ℝ)))^(4575/1024 : ℝ) := by
    rw [show (1859658134563043663/1860000000000000000 : ℝ)+(139974439987/148800000000000 : ℝ)*((3871/25000 : ℝ)+(551/5000 : ℝ))=(10000655214423229/10000000000000000 : ℝ) by norm_num, show 1+(4804094132372339/20000000000000000000 : ℝ)+(1051270228813157/20000000000000000000 : ℝ)=(2500731920545148187/2500000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(4804094132372339/20000000000000000000 : ℝ) ≤ ((1859658134563043663/1860000000000000000 : ℝ)+2*(139974439987/148800000000000 : ℝ)*(3871/25000 : ℝ))^(4575/1024 : ℝ) := by
    rw [show (1859658134563043663/1860000000000000000 : ℝ)+2*(139974439987/148800000000000 : ℝ)*(3871/25000 : ℝ)=(1000107513774319/1000000000000000 : ℝ) by norm_num, show 1+2*(4804094132372339/20000000000000000000 : ℝ)=(10004804094132372339/10000000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (1859658134563043663/1860000000000000000 : ℝ)*(X 1 0+X 2 0)+(139974439987/148800000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4575/1024 : ℝ)) (lo := (551/5000 : ℝ)) (hi := (3871/25000 : ℝ)) (c := (1859658134563043663/1860000000000000000 : ℝ)) (alpha := (139974439987/148800000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (1859658134563043663/1860000000000000000 : ℝ)*(X 0 1+X 2 1)+(139974439987/148800000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4575/1024 : ℝ)) (lo := (551/5000 : ℝ)) (hi := (3871/25000 : ℝ)) (c := (1859658134563043663/1860000000000000000 : ℝ)) (alpha := (139974439987/148800000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (1859658134563043663/1860000000000000000 : ℝ)*(X 0 2+X 1 2)+(139974439987/148800000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4575/1024 : ℝ)) (lo := (551/5000 : ℝ)) (hi := (3871/25000 : ℝ)) (c := (1859658134563043663/1860000000000000000 : ℝ)) (alpha := (139974439987/148800000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-323737081/2000000000 : ℝ)*X 0 0+(5399810613/10000000000 : ℝ)*X 0 1+(215992401/400000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1540_box_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((2635523653/5000000000 : ℝ)*X 1 0+(-1797495867/10000000000 : ℝ)*X 1 1+(674976321/1250000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1540_box_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((164720241/312500000 : ℝ)*X 2 0+(5399810203/10000000000 : ℝ)*X 2 1+(-359499163/2000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1540_box_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((111468967/250000000 : ℝ)*X 0 0+(4162791093/10000000000 : ℝ)*X 0 1+(416279121/1000000000 : ℝ)*X 0 2+(111468967/250000000 : ℝ)*X 1 0+(4162791093/10000000000 : ℝ)*X 1 1+(416279121/1000000000 : ℝ)*X 1 2+(111468967/250000000 : ℝ)*X 2 0+(4162791093/10000000000 : ℝ)*X 2 1+(416279121/1000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1540_box_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-2041595999/10000000000 : ℝ)*X 0 0+(327776541/625000000 : ℝ)*X 0 1+(5244425323/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1540_box_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((672374839/1250000000 : ℝ)*X 1 0+(-1861997633/10000000000 : ℝ)*X 1 1+(5244425179/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1540_box_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((268949949/500000000 : ℝ)*X 2 0+(65555313/125000000 : ℝ)*X 2 1+(-116374841/625000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1540_box_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((4052506553/10000000000 : ℝ)*X 0 0+(34107707/78125000 : ℝ)*X 0 1+(4365786311/10000000000 : ℝ)*X 0 2+(4052506553/10000000000 : ℝ)*X 1 0+(34107707/78125000 : ℝ)*X 1 1+(4365786311/10000000000 : ℝ)*X 1 2+(4052506553/10000000000 : ℝ)*X 2 0+(34107707/78125000 : ℝ)*X 2 1+(4365786311/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1540_box_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp8 : ((-976042837/5000000000 : ℝ)*X 0 0+(513526637/1000000000 : ℝ)*X 0 1+(67752217/125000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1540_box_8 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp9 : ((2628446713/5000000000 : ℝ)*X 1 0+(-894401277/5000000000 : ℝ)*X 1 1+(1084035381/2000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1540_box_9 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp10 : ((5256893577/10000000000 : ℝ)*X 2 0+(5420177181/10000000000 : ℝ)*X 2 1+(-111800123/625000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1540_box_10 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp11 : ((4510859279/10000000000 : ℝ)*X 0 0+(258509427/625000000 : ℝ)*X 0 1+(1034037699/2500000000 : ℝ)*X 0 2+(4510859279/10000000000 : ℝ)*X 1 0+(258509427/625000000 : ℝ)*X 1 1+(1034037699/2500000000 : ℝ)*X 1 2+(4510859279/10000000000 : ℝ)*X 2 0+(258509427/625000000 : ℝ)*X 2 1+(1034037699/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1540_box_11 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp12 : ((-341599857/2000000000 : ℝ)*X 0 0+(1376387811/2500000000 : ℝ)*X 0 1+(1045876429/2000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1540_box_12 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp13 : ((5389450411/10000000000 : ℝ)*X 1 0+(-93403377/500000000 : ℝ)*X 1 1+(5229381893/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1540_box_13 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp14 : ((538945021/1000000000 : ℝ)*X 2 0+(5229382001/10000000000 : ℝ)*X 2 1+(-934033833/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1540_box_14 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp15 : ((401231427/1000000000 : ℝ)*X 0 0+(4385414977/10000000000 : ℝ)*X 0 1+(877082997/2000000000 : ℝ)*X 0 2+(401231427/1000000000 : ℝ)*X 1 0+(4385414977/10000000000 : ℝ)*X 1 1+(877082997/2000000000 : ℝ)*X 1 2+(401231427/1000000000 : ℝ)*X 2 0+(4385414977/10000000000 : ℝ)*X 2 1+(877082997/2000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1540_box_15 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  refine ⟨?_,?_,?_,?_⟩
  ·
    have hcertificate_margin : (-63779/100000 : ℝ) ≤ (-2471342420624024588282335502409/3875000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (9257479/50000000000000 : ℝ)*(upper1) + (70297143/100000000000000 : ℝ)*(lower2) + (847411/4000000000000 : ℝ)*(lower3) + (18669969/50000000000000 : ℝ)*(upper5) + (566125112171093/25000000000000 : ℝ)*(major0) + (566125112171093/25000000000000 : ℝ)*(major1) + (566125112171093/25000000000000 : ℝ)*(major2) + (34752929/2500000000000 : ℝ)*(sp2) + (310788803/100000000000000 : ℝ)*(sp3) + (3182967378936861/100000000000000 : ℝ)*(sp4) + (318297145690247/10000000000000 : ℝ)*(sp5) + (318297006678531/10000000000000 : ℝ)*(sp6) + (273457597841943/20000000000000 : ℝ)*(sp7) + (4077965609/100000000000000 : ℝ)*(sp12) + (683644149999259/50000000000000 : ℝ)*(f.failure) + (318297145690247/10000000000000 : ℝ)*(f.sum) + (6018860843869/1860000000000000000000000000 : ℝ)*base66 + (73029216791321159/46500000000000000000000000000000 : ℝ)*base67 + (190038902543321159/46500000000000000000000000000000 : ℝ)*base69 + (469121408795321159/46500000000000000000000000000000 : ℝ)*base71 + (2495412768949/1860000000000000000000000000 : ℝ)*base74 + (62623800470321159/46500000000000000000000000000000 : ℝ)*base75 + (12586184424678841/46500000000000000000000000000000 : ℝ)*base78 + (282896110529321159/46500000000000000000000000000000 : ℝ)*base79 + (8232156898691/1860000000000000000000000000 : ℝ)*base81 + (12144051/2500000000000000000000 : ℝ)*base90 + (12144051/2500000000000000000000 : ℝ)*base92 + (12144051/2500000000000000000000 : ℝ)*base94 + hcertificate_margin
  ·
    have hcertificate_margin : (1469/2500 : ℝ) ≤ (18216348052630589206957828195347/31000000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (81031533/100000000000000 : ℝ)*(lower1) + (51563259/50000000000000 : ℝ)*(upper4) + (379033/1250000000000 : ℝ)*(lower5) + (2342668760125269/100000000000000 : ℝ)*(major0) + (2342668760125269/100000000000000 : ℝ)*(major1) + (2342668760125269/100000000000000 : ℝ)*(major2) + (812814701016489/25000000000000 : ℝ)*(sp0) + (812814721806977/25000000000000 : ℝ)*(sp1) + (203203847626359/6250000000000 : ℝ)*(sp2) + (44202584280281/3125000000000 : ℝ)*(sp3) + (54248229/1000000000000 : ℝ)*(sp5) + (343753633/12500000000000 : ℝ)*(sp6) + (1520103199/50000000000000 : ℝ)*(sp7) + (5507984853/100000000000000 : ℝ)*(sp8) + (141448573717539/10000000000000 : ℝ)*(f.failure) + (3251264312050809/100000000000000 : ℝ)*(f.sum) + (3168620298459/2480000000000000000000000000 : ℝ)*base66 + (101266046743864051/62000000000000000000000000000000 : ℝ)*base68 + (256169374855864051/62000000000000000000000000000000 : ℝ)*base70 + (251729072743864051/62000000000000000000000000000000 : ℝ)*base72 + (5949268654939/2480000000000000000000000000 : ℝ)*base74 + (57471394423864051/62000000000000000000000000000000 : ℝ)*base76 + (6669331656135949/62000000000000000000000000000000 : ℝ)*base77 + (166119372108135949/62000000000000000000000000000000 : ℝ)*base79 + (1006194336581/2480000000000000000000000000 : ℝ)*base81 + (1/100000000000000 : ℝ)*base86 + (1/100000000000000 : ℝ)*base88 + (1270971/500000000000000000000 : ℝ)*base90 + (1270971/500000000000000000000 : ℝ)*base92 + (1270971/500000000000000000000 : ℝ)*base94 + hcertificate_margin
  ·
    have hcertificate_margin : (16123/20000 : ℝ) ≤ (3123924273855261085960371049733/3875000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (136107717/100000000000000 : ℝ)*(lower2) + (39666153/25000000000000 : ℝ)*(lower3) + (10521229/100000000000000 : ℝ)*(upper4) + (8000817/50000000000000 : ℝ)*(lower5) + (633277446449141/25000000000000 : ℝ)*(major0) + (633277446449141/25000000000000 : ℝ)*(major1) + (633277446449141/25000000000000 : ℝ)*(major2) + (13230033393/20000000000000 : ℝ)*(sp2) + (12304693537/50000000000000 : ℝ)*(sp3) + (5887147/10000000000000 : ℝ)*(sp4) + (438734306626511/12500000000000 : ℝ)*(sp8) + (1754937255941779/50000000000000 : ℝ)*(sp9) + (1754904180858297/50000000000000 : ℝ)*(sp10) + (764723991725307/50000000000000 : ℝ)*(sp11) + (191184074104711/12500000000000 : ℝ)*(f.failure) + (1754937255941779/50000000000000 : ℝ)*(f.sum) + (5195124962927/1860000000000000000000000000 : ℝ)*base65 + (317372283341430983/46500000000000000000000000000000 : ℝ)*base67 + (462050633784569017/46500000000000000000000000000000 : ℝ)*base70 + (611267671824569017/46500000000000000000000000000000 : ℝ)*base72 + (9424835988887/1860000000000000000000000000 : ℝ)*base73 + (362850579534569017/46500000000000000000000000000000 : ℝ)*base76 + (148428113439569017/46500000000000000000000000000000 : ℝ)*base78 + (381780351257069017/46500000000000000000000000000000 : ℝ)*base80 + (3006228541547/1860000000000000000000000000 : ℝ)*base81 + (1/100000000000000 : ℝ)*base87 + (2409279/625000000000000000000 : ℝ)*base90 + (2409279/625000000000000000000 : ℝ)*base92 + (2409279/625000000000000000000 : ℝ)*base94 + hcertificate_margin
  ·
    have hcertificate_margin : (-4309/5000 : ℝ) ≤ (-5342992681955644018542524346147/6200000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (28388097/50000000000000 : ℝ)*(upper3) + (28295159/50000000000000 : ℝ)*(lower4) + (2995893/100000000000000 : ℝ)*(upper5) + (514572476243131/20000000000000 : ℝ)*(major0) + (514572476243131/20000000000000 : ℝ)*(major1) + (514572476243131/20000000000000 : ℝ)*(major2) + (1590345799/50000000000000 : ℝ)*(sp4) + (101579901051/100000000000000 : ℝ)*(sp5) + (86092223471/100000000000000 : ℝ)*(sp6) + (6737081133/25000000000000 : ℝ)*(sp7) + (724194487713971/20000000000000 : ℝ)*(sp12) + (1810437019680201/50000000000000 : ℝ)*(sp13) + (1810444763518991/50000000000000 : ℝ)*(sp14) + (776723980976303/50000000000000 : ℝ)*(sp15) + (776737455138569/50000000000000 : ℝ)*(f.failure) + (1810487809630727/50000000000000 : ℝ)*(f.sum) + (112015475933/297600000000000000000000000 : ℝ)*base65 + (17187899174358647/37200000000000000000000000000000 : ℝ)*base68 + (336265975717158647/37200000000000000000000000000000 : ℝ)*base70 + (66395757528041353/37200000000000000000000000000000 : ℝ)*base71 + (2933837138351/1488000000000000000000000000 : ℝ)*base74 + (240892205996358647/37200000000000000000000000000000 : ℝ)*base76 + (10104713167158647/37200000000000000000000000000000 : ℝ)*base78 + (55616744824841353/37200000000000000000000000000000 : ℝ)*base79 + (1662819390163/297600000000000000000000000 : ℝ)*base82 + (1/100000000000000 : ℝ)*base84 + (1/100000000000000 : ℝ)*base86 + (1/100000000000000 : ℝ)*base88 + (16557359/2500000000000000000000 : ℝ)*base89 + (16557359/2500000000000000000000 : ℝ)*base91 + (16557359/2500000000000000000000 : ℝ)*base93 + hcertificate_margin
theorem rectangle_w1540_box (p A d : ℝ) (hA : A ≤ 3) (hpa : (4575/1024 : ℝ) ≤ p) (hpb : p ≤ (4577/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (82809911/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (3871/25000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (551/5000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(63779/100000 : ℝ) ≤ X j i ∧ X j i ≤ -(1469/2500 : ℝ) else (16123/20000 : ℝ) ≤ X j i ∧ X j i ≤ (4309/5000 : ℝ) := by
  exact frame_box_of_interval_base (base_rectangle_w1540_box p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
theorem rectangle_block_w1540_b2 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4575/1024 : ℝ) ≤ p) (hpb : p ≤ (4577/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (82809911/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (3097/20000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11019/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(63779/100000 : ℝ) ≤ X j i ∧ X j i ≤ -(1469/2500 : ℝ) else (16123/20000 : ℝ) ≤ X j i ∧ X j i ≤ (4309/5000 : ℝ) := by
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have h0 := rectangle_w1540_s6 p A d hA hpa hpb X hX hsign hratio hlower
  have h1 := rectangle_w1540_box p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h0 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h0 i h hih).1; nlinarith only [hh,hmain i])
  exact h1
end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem solution (p A d : ℝ) (hA : A ≤ 3) (hpa : (4575/1024 : ℝ) ≤ p) (hpb : p ≤ (4577/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (82809911/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (3097/20000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11019/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(63779/100000 : ℝ) ≤ X j i ∧ X j i ≤ -(1469/2500 : ℝ) else (16123/20000 : ℝ) ≤ X j i ∧ X j i ≤ (4309/5000 : ℝ) := by
  exact HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1540_b2 p A d hA hpa hpb X hX hsign hratio hlower

#print axioms solution
