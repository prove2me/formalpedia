-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1312_b1
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T20:40:27.605752+00:00
-- url     : https://prove2.me/submissions/ef666b79-442c-4d8f-b8b1-42b1c3cee3ee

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
theorem support_rectangle_w1312_s3_0 (p : ℝ) (hpa : (4271/1024 : ℝ) ≤ p) (hpb : p ≤ (267/64 : ℝ)) (x : Fin 3 → ℝ) :
    (-129255041/625000000 : ℝ)*x 0 + (5431186897/10000000000 : ℝ)*x 1 + (5228080469/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (129255041/625000000 : ℝ)^267 ≤ (1572880766591/12500000000000 : ℝ)^203 := by
    have hnat : (129255041 : ℕ)^267*12500000000000^203 ≤ 1572880766591^203*625000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      129255041 625000000 1572880766591 12500000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5431186897/10000000000 : ℝ)^267 ≤ (44803791441763/100000000000000 : ℝ)^203 := by
    have hnat : (5431186897 : ℕ)^267*100000000000000^203 ≤ 44803791441763^203*10000000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5431186897 10000000000 44803791441763 100000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5228080469/10000000000 : ℝ)^267 ≤ (42613162409659/100000000000000 : ℝ)^203 := by
    have hnat : (5228080469 : ℕ)^267*100000000000000^203 ≤ 42613162409659^203*10000000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5228080469 10000000000 42613162409659 100000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (267/64 : ℝ)) 267 203 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-129255041/625000000 : ℝ), (5431186897/10000000000 : ℝ), (5228080469/10000000000 : ℝ)] ![(1572880766591/12500000000000 : ℝ), (44803791441763/100000000000000 : ℝ), (42613162409659/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-129255041/625000000 : ℝ)|^267 ≤ (1572880766591/12500000000000 : ℝ)^203
        have hw : |(-129255041/625000000 : ℝ)|=(129255041/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5431186897/10000000000 : ℝ)|^267 ≤ (44803791441763/100000000000000 : ℝ)^203
        have hw : |(5431186897/10000000000 : ℝ)|=(5431186897/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5228080469/10000000000 : ℝ)|^267 ≤ (42613162409659/100000000000000 : ℝ)^203
        have hw : |(5228080469/10000000000 : ℝ)|=(5228080469/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1312_s3_1 (p : ℝ) (hpa : (4271/1024 : ℝ) ≤ p) (hpb : p ≤ (267/64 : ℝ)) (x : Fin 3 → ℝ) :
    (5353790113/10000000000 : ℝ)*x 0 + (-542991681/2500000000 : ℝ)*x 1 + (2614040263/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5353790113/10000000000 : ℝ)^267 ≤ (1373934946659/3125000000000 : ℝ)^203 := by
    have hnat : (5353790113 : ℕ)^267*3125000000000^203 ≤ 1373934946659^203*10000000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5353790113 10000000000 1373934946659 3125000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (542991681/2500000000 : ℝ)^267 ≤ (1342091867253/10000000000000 : ℝ)^203 := by
    have hnat : (542991681 : ℕ)^267*10000000000000^203 ≤ 1342091867253^203*2500000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      542991681 2500000000 1342091867253 10000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2614040263/5000000000 : ℝ)^267 ≤ (4261316302073/10000000000000 : ℝ)^203 := by
    have hnat : (2614040263 : ℕ)^267*10000000000000^203 ≤ 4261316302073^203*5000000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2614040263 5000000000 4261316302073 10000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (267/64 : ℝ)) 267 203 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5353790113/10000000000 : ℝ), (-542991681/2500000000 : ℝ), (2614040263/5000000000 : ℝ)] ![(1373934946659/3125000000000 : ℝ), (1342091867253/10000000000000 : ℝ), (4261316302073/10000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5353790113/10000000000 : ℝ)|^267 ≤ (1373934946659/3125000000000 : ℝ)^203
        have hw : |(5353790113/10000000000 : ℝ)|=(5353790113/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-542991681/2500000000 : ℝ)|^267 ≤ (1342091867253/10000000000000 : ℝ)^203
        have hw : |(-542991681/2500000000 : ℝ)|=(542991681/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2614040263/5000000000 : ℝ)|^267 ≤ (4261316302073/10000000000000 : ℝ)^203
        have hw : |(2614040263/5000000000 : ℝ)|=(2614040263/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1312_s3_2 (p : ℝ) (hpa : (4271/1024 : ℝ) ≤ p) (hpb : p ≤ (267/64 : ℝ)) (x : Fin 3 → ℝ) :
    (2676895129/5000000000 : ℝ)*x 0 + (65351001/125000000 : ℝ)*x 1 + (-27149589/125000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2676895129/5000000000 : ℝ)^267 ≤ (8793183971851/20000000000000 : ℝ)^203 := by
    have hnat : (2676895129 : ℕ)^267*20000000000000^203 ≤ 8793183971851^203*5000000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2676895129 5000000000 8793183971851 20000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (65351001/125000000 : ℝ)^267 ≤ (5326644779921/12500000000000 : ℝ)^203 := by
    have hnat : (65351001 : ℕ)^267*12500000000000^203 ≤ 5326644779921^203*125000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      65351001 125000000 5326644779921 12500000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (27149589/125000000 : ℝ)^267 ≤ (6710460945463/50000000000000 : ℝ)^203 := by
    have hnat : (27149589 : ℕ)^267*50000000000000^203 ≤ 6710460945463^203*125000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      27149589 125000000 6710460945463 50000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (267/64 : ℝ)) 267 203 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2676895129/5000000000 : ℝ), (65351001/125000000 : ℝ), (-27149589/125000000 : ℝ)] ![(8793183971851/20000000000000 : ℝ), (5326644779921/12500000000000 : ℝ), (6710460945463/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2676895129/5000000000 : ℝ)|^267 ≤ (8793183971851/20000000000000 : ℝ)^203
        have hw : |(2676895129/5000000000 : ℝ)|=(2676895129/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(65351001/125000000 : ℝ)|^267 ≤ (5326644779921/12500000000000 : ℝ)^203
        have hw : |(65351001/125000000 : ℝ)|=(65351001/125000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-27149589/125000000 : ℝ)|^267 ≤ (6710460945463/50000000000000 : ℝ)^203
        have hw : |(-27149589/125000000 : ℝ)|=(27149589/125000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1312_s3_3 (p : ℝ) (hpa : (4271/1024 : ℝ) ≤ p) (hpb : p ≤ (267/64 : ℝ)) (x : Fin 3 → ℝ) :
    (541657667/1250000000 : ℝ)*x 0 + (4127779811/10000000000 : ℝ)*x 1 + (4548404623/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (541657667/1250000000 : ℝ)^267 ≤ (33289952056143/100000000000000 : ℝ)^203 := by
    have hnat : (541657667 : ℕ)^267*100000000000000^203 ≤ 33289952056143^203*1250000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      541657667 1250000000 33289952056143 100000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4127779811/10000000000 : ℝ)^267 ≤ (31229361933247/100000000000000 : ℝ)^203 := by
    have hnat : (4127779811 : ℕ)^267*100000000000000^203 ≤ 31229361933247^203*10000000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4127779811 10000000000 31229361933247 100000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4548404623/10000000000 : ℝ)^267 ≤ (7096137199647/20000000000000 : ℝ)^203 := by
    have hnat : (4548404623 : ℕ)^267*20000000000000^203 ≤ 7096137199647^203*10000000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4548404623 10000000000 7096137199647 20000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (267/64 : ℝ)) 267 203 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(541657667/1250000000 : ℝ), (4127779811/10000000000 : ℝ), (4548404623/10000000000 : ℝ)] ![(33289952056143/100000000000000 : ℝ), (31229361933247/100000000000000 : ℝ), (7096137199647/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(541657667/1250000000 : ℝ)|^267 ≤ (33289952056143/100000000000000 : ℝ)^203
        have hw : |(541657667/1250000000 : ℝ)|=(541657667/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4127779811/10000000000 : ℝ)|^267 ≤ (31229361933247/100000000000000 : ℝ)^203
        have hw : |(4127779811/10000000000 : ℝ)|=(4127779811/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4548404623/10000000000 : ℝ)|^267 ≤ (7096137199647/20000000000000 : ℝ)^203
        have hw : |(4548404623/10000000000 : ℝ)|=(4548404623/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1312_s3_4 (p : ℝ) (hpa : (4271/1024 : ℝ) ≤ p) (hpb : p ≤ (267/64 : ℝ)) (x : Fin 3 → ℝ) :
    (-1034050917/5000000000 : ℝ)*x 0 + (653617861/1250000000 : ℝ)*x 1 + (2715159557/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1034050917/5000000000 : ℝ)^267 ≤ (3145803903253/25000000000000 : ℝ)^203 := by
    have hnat : (1034050917 : ℕ)^267*25000000000000^203 ≤ 3145803903253^203*5000000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1034050917 5000000000 3145803903253 25000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (653617861/1250000000 : ℝ)^267 ≤ (5327801031101/12500000000000 : ℝ)^203 := by
    have hnat : (653617861 : ℕ)^267*12500000000000^203 ≤ 5327801031101^203*1250000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      653617861 1250000000 5327801031101 12500000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2715159557/5000000000 : ℝ)^267 ≤ (8958875222807/20000000000000 : ℝ)^203 := by
    have hnat : (2715159557 : ℕ)^267*20000000000000^203 ≤ 8958875222807^203*5000000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2715159557 5000000000 8958875222807 20000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (267/64 : ℝ)) 267 203 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1034050917/5000000000 : ℝ), (653617861/1250000000 : ℝ), (2715159557/5000000000 : ℝ)] ![(3145803903253/25000000000000 : ℝ), (5327801031101/12500000000000 : ℝ), (8958875222807/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1034050917/5000000000 : ℝ)|^267 ≤ (3145803903253/25000000000000 : ℝ)^203
        have hw : |(-1034050917/5000000000 : ℝ)|=(1034050917/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(653617861/1250000000 : ℝ)|^267 ≤ (5327801031101/12500000000000 : ℝ)^203
        have hw : |(653617861/1250000000 : ℝ)|=(653617861/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2715159557/5000000000 : ℝ)|^267 ≤ (8958875222807/20000000000000 : ℝ)^203
        have hw : |(2715159557/5000000000 : ℝ)|=(2715159557/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1312_s3_5 (p : ℝ) (hpa : (4271/1024 : ℝ) ≤ p) (hpb : p ≤ (267/64 : ℝ)) (x : Fin 3 → ℝ) :
    (2650828751/5000000000 : ℝ)*x 0 + (-1969728157/10000000000 : ℝ)*x 1 + (2715159539/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2650828751/5000000000 : ℝ)^267 ≤ (43403692361591/100000000000000 : ℝ)^203 := by
    have hnat : (2650828751 : ℕ)^267*100000000000000^203 ≤ 43403692361591^203*5000000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2650828751 5000000000 43403692361591 100000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1969728157/10000000000 : ℝ)^267 ≤ (2950482977979/25000000000000 : ℝ)^203 := by
    have hnat : (1969728157 : ℕ)^267*25000000000000^203 ≤ 2950482977979^203*10000000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1969728157 10000000000 2950482977979 25000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2715159539/5000000000 : ℝ)^267 ≤ (44794375723449/100000000000000 : ℝ)^203 := by
    have hnat : (2715159539 : ℕ)^267*100000000000000^203 ≤ 44794375723449^203*5000000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2715159539 5000000000 44794375723449 100000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (267/64 : ℝ)) 267 203 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2650828751/5000000000 : ℝ), (-1969728157/10000000000 : ℝ), (2715159539/5000000000 : ℝ)] ![(43403692361591/100000000000000 : ℝ), (2950482977979/25000000000000 : ℝ), (44794375723449/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2650828751/5000000000 : ℝ)|^267 ≤ (43403692361591/100000000000000 : ℝ)^203
        have hw : |(2650828751/5000000000 : ℝ)|=(2650828751/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1969728157/10000000000 : ℝ)|^267 ≤ (2950482977979/25000000000000 : ℝ)^203
        have hw : |(-1969728157/10000000000 : ℝ)|=(1969728157/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2715159539/5000000000 : ℝ)|^267 ≤ (44794375723449/100000000000000 : ℝ)^203
        have hw : |(2715159539/5000000000 : ℝ)|=(2715159539/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1312_s3_6 (p : ℝ) (hpa : (4271/1024 : ℝ) ≤ p) (hpb : p ≤ (267/64 : ℝ)) (x : Fin 3 → ℝ) :
    (1325414409/2500000000 : ℝ)*x 0 + (678789869/1250000000 : ℝ)*x 1 + (-984864073/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1325414409/2500000000 : ℝ)^267 ≤ (43403693804487/100000000000000 : ℝ)^203 := by
    have hnat : (1325414409 : ℕ)^267*100000000000000^203 ≤ 43403693804487^203*2500000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1325414409 2500000000 43403693804487 100000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (678789869/1250000000 : ℝ)^267 ≤ (44794374356401/100000000000000 : ℝ)^203 := by
    have hnat : (678789869 : ℕ)^267*100000000000000^203 ≤ 44794374356401^203*1250000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      678789869 1250000000 44794374356401 100000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (984864073/5000000000 : ℝ)^267 ≤ (11801931825229/100000000000000 : ℝ)^203 := by
    have hnat : (984864073 : ℕ)^267*100000000000000^203 ≤ 11801931825229^203*5000000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      984864073 5000000000 11801931825229 100000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (267/64 : ℝ)) 267 203 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1325414409/2500000000 : ℝ), (678789869/1250000000 : ℝ), (-984864073/5000000000 : ℝ)] ![(43403693804487/100000000000000 : ℝ), (44794374356401/100000000000000 : ℝ), (11801931825229/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1325414409/2500000000 : ℝ)|^267 ≤ (43403693804487/100000000000000 : ℝ)^203
        have hw : |(1325414409/2500000000 : ℝ)|=(1325414409/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(678789869/1250000000 : ℝ)|^267 ≤ (44794374356401/100000000000000 : ℝ)^203
        have hw : |(678789869/1250000000 : ℝ)|=(678789869/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-984864073/5000000000 : ℝ)|^267 ≤ (11801931825229/100000000000000 : ℝ)^203
        have hw : |(-984864073/5000000000 : ℝ)|=(984864073/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1312_s3_7 (p : ℝ) (hpa : (4271/1024 : ℝ) ≤ p) (hpb : p ≤ (267/64 : ℝ)) (x : Fin 3 → ℝ) :
    (4333304681/10000000000 : ℝ)*x 0 + (4546618343/10000000000 : ℝ)*x 1 + (4129577331/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4333304681/10000000000 : ℝ)^267 ≤ (16645195017529/50000000000000 : ℝ)^203 := by
    have hnat : (4333304681 : ℕ)^267*50000000000000^203 ≤ 16645195017529^203*10000000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4333304681 10000000000 16645195017529 50000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4546618343/10000000000 : ℝ)^267 ≤ (8865589966821/25000000000000 : ℝ)^203 := by
    have hnat : (4546618343 : ℕ)^267*25000000000000^203 ≤ 8865589966821^203*10000000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4546618343 10000000000 8865589966821 25000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4129577331/10000000000 : ℝ)^267 ≤ (31247250080093/100000000000000 : ℝ)^203 := by
    have hnat : (4129577331 : ℕ)^267*100000000000000^203 ≤ 31247250080093^203*10000000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4129577331 10000000000 31247250080093 100000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (267/64 : ℝ)) 267 203 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4333304681/10000000000 : ℝ), (4546618343/10000000000 : ℝ), (4129577331/10000000000 : ℝ)] ![(16645195017529/50000000000000 : ℝ), (8865589966821/25000000000000 : ℝ), (31247250080093/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4333304681/10000000000 : ℝ)|^267 ≤ (16645195017529/50000000000000 : ℝ)^203
        have hw : |(4333304681/10000000000 : ℝ)|=(4333304681/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4546618343/10000000000 : ℝ)|^267 ≤ (8865589966821/25000000000000 : ℝ)^203
        have hw : |(4546618343/10000000000 : ℝ)|=(4546618343/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4129577331/10000000000 : ℝ)|^267 ≤ (31247250080093/100000000000000 : ℝ)^203
        have hw : |(4129577331/10000000000 : ℝ)|=(4129577331/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1312_s3 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4271/1024 : ℝ) ≤ p) (hpb : p ≤ (267/64 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (153547737/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (4057/25000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (603/6250 : ℝ)*pair X i i ≤ pair X i h) :
    (1343/12500 : ℝ)*pair X 0 0 ≤ pair X 0 1 ∧ pair X 0 1 ≤ (15041/100000 : ℝ)*pair X 0 0 := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (4057/25000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (603/6250 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (4057/25000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (603/6250 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (4057/25000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (603/6250 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (4057/25000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (603/6250 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (4057/25000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (603/6250 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (4057/25000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (603/6250 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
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
  have hpowlo : (603/6250 : ℝ) ^ (4271/1024 : ℝ) ≤ (726275029520537/12500000000000000000 : ℝ) := by
    have hpowers : (603/6250 : ℝ)^4271 ≤ (726275029520537/12500000000000000000 : ℝ)^1024 := by
      have hnat : (603 : ℕ)^4271*12500000000000000000^1024 ≤ 726275029520537^1024*6250^4271 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        603 6250 726275029520537 12500000000000000000 4271 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (603/6250 : ℝ)) (X := (726275029520537/12500000000000000000 : ℝ)) (by norm_num) (by norm_num) 4271 1024 (by norm_num) hpowers
    exact h
  have hpowhi : (4057/25000 : ℝ) ^ (4271/1024 : ℝ) ≤ (50827121908465071/100000000000000000000 : ℝ) := by
    have hpowers : (4057/25000 : ℝ)^4271 ≤ (50827121908465071/100000000000000000000 : ℝ)^1024 := by
      have hnat : (4057 : ℕ)^4271*100000000000000000000^1024 ≤ 50827121908465071^1024*25000^4271 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        4057 25000 50827121908465071 100000000000000000000 4271 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (4057/25000 : ℝ)) (X := (50827121908465071/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 4271 1024 (by norm_num) hpowers
    exact h
  have hcorner00 : (6250726275029520537/6250000000000000000 : ℝ) ≤ (5000139297172887/5000000000000000 : ℝ) ^ (4271/1024 : ℝ) := by
    have hpowers : (6250726275029520537/6250000000000000000 : ℝ)^1024 ≤ (5000139297172887/5000000000000000 : ℝ)^4271 := by
      have hnat : (6250726275029520537 : ℕ)^1024*5000000000000000^4271 ≤ 5000139297172887^4271*6250000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        6250726275029520537 6250000000000000000 5000139297172887 5000000000000000 1024 4271 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5000139297172887/5000000000000000 : ℝ)) (X := (6250726275029520537/6250000000000000000 : ℝ)) (by norm_num) 4271 1024 (by norm_num) hpowers
    exact h
  have hcorner10 : (100056637322144629367/100000000000000000000 : ℝ) ≤ (10001357624347617/10000000000000000 : ℝ) ^ (4271/1024 : ℝ) := by
    have hpowers : (100056637322144629367/100000000000000000000 : ℝ)^1024 ≤ (10001357624347617/10000000000000000 : ℝ)^4271 := by
      have hnat : (100056637322144629367 : ℕ)^1024*10000000000000000^4271 ≤ 10001357624347617^4271*100000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        100056637322144629367 100000000000000000000 10001357624347617 10000000000000000 1024 4271 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10001357624347617/10000000000000000 : ℝ)) (X := (100056637322144629367/100000000000000000000 : ℝ)) (by norm_num) 4271 1024 (by norm_num) hpowers
    exact h
  have hcorner11 : (50050827121908465071/50000000000000000000 : ℝ) ≤ (500121832717473/500000000000000 : ℝ) ^ (4271/1024 : ℝ) := by
    have hpowers : (50050827121908465071/50000000000000000000 : ℝ)^1024 ≤ (500121832717473/500000000000000 : ℝ)^4271 := by
      have hnat : (50050827121908465071 : ℕ)^1024*500000000000000^4271 ≤ 500121832717473^4271*50000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50050827121908465071 50000000000000000000 500121832717473 500000000000000 1024 4271 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (500121832717473/500000000000000 : ℝ)) (X := (50050827121908465071/50000000000000000000 : ℝ)) (by norm_num) 4271 1024 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(726275029520537/12500000000000000000 : ℝ) ≤ ((8222626523484953799/8225000000000000000 : ℝ)+2*(1079030001843/658000000000000 : ℝ)*(603/6250 : ℝ))^(4271/1024 : ℝ) := by
    rw [show (8222626523484953799/8225000000000000000 : ℝ)+2*(1079030001843/658000000000000 : ℝ)*(603/6250 : ℝ)=(5000139297172887/5000000000000000 : ℝ) by norm_num, show 1+2*(726275029520537/12500000000000000000 : ℝ)=(6250726275029520537/6250000000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(50827121908465071/100000000000000000000 : ℝ)+(726275029520537/12500000000000000000 : ℝ) ≤ ((8222626523484953799/8225000000000000000 : ℝ)+(1079030001843/658000000000000 : ℝ)*((4057/25000 : ℝ)+(603/6250 : ℝ)))^(4271/1024 : ℝ) := by
    rw [show (8222626523484953799/8225000000000000000 : ℝ)+(1079030001843/658000000000000 : ℝ)*((4057/25000 : ℝ)+(603/6250 : ℝ))=(10001357624347617/10000000000000000 : ℝ) by norm_num, show 1+(50827121908465071/100000000000000000000 : ℝ)+(726275029520537/12500000000000000000 : ℝ)=(100056637322144629367/100000000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(50827121908465071/100000000000000000000 : ℝ) ≤ ((8222626523484953799/8225000000000000000 : ℝ)+2*(1079030001843/658000000000000 : ℝ)*(4057/25000 : ℝ))^(4271/1024 : ℝ) := by
    rw [show (8222626523484953799/8225000000000000000 : ℝ)+2*(1079030001843/658000000000000 : ℝ)*(4057/25000 : ℝ)=(500121832717473/500000000000000 : ℝ) by norm_num, show 1+2*(50827121908465071/100000000000000000000 : ℝ)=(50050827121908465071/50000000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (8222626523484953799/8225000000000000000 : ℝ)*(X 1 0+X 2 0)+(1079030001843/658000000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4271/1024 : ℝ)) (lo := (603/6250 : ℝ)) (hi := (4057/25000 : ℝ)) (c := (8222626523484953799/8225000000000000000 : ℝ)) (alpha := (1079030001843/658000000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (8222626523484953799/8225000000000000000 : ℝ)*(X 0 1+X 2 1)+(1079030001843/658000000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4271/1024 : ℝ)) (lo := (603/6250 : ℝ)) (hi := (4057/25000 : ℝ)) (c := (8222626523484953799/8225000000000000000 : ℝ)) (alpha := (1079030001843/658000000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (8222626523484953799/8225000000000000000 : ℝ)*(X 0 2+X 1 2)+(1079030001843/658000000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4271/1024 : ℝ)) (lo := (603/6250 : ℝ)) (hi := (4057/25000 : ℝ)) (c := (8222626523484953799/8225000000000000000 : ℝ)) (alpha := (1079030001843/658000000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-129255041/625000000 : ℝ)*X 0 0+(5431186897/10000000000 : ℝ)*X 0 1+(5228080469/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1312_s3_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((5353790113/10000000000 : ℝ)*X 1 0+(-542991681/2500000000 : ℝ)*X 1 1+(2614040263/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1312_s3_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((2676895129/5000000000 : ℝ)*X 2 0+(65351001/125000000 : ℝ)*X 2 1+(-27149589/125000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1312_s3_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((541657667/1250000000 : ℝ)*X 0 0+(4127779811/10000000000 : ℝ)*X 0 1+(4548404623/10000000000 : ℝ)*X 0 2+(541657667/1250000000 : ℝ)*X 1 0+(4127779811/10000000000 : ℝ)*X 1 1+(4548404623/10000000000 : ℝ)*X 1 2+(541657667/1250000000 : ℝ)*X 2 0+(4127779811/10000000000 : ℝ)*X 2 1+(4548404623/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1312_s3_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-1034050917/5000000000 : ℝ)*X 0 0+(653617861/1250000000 : ℝ)*X 0 1+(2715159557/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1312_s3_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((2650828751/5000000000 : ℝ)*X 1 0+(-1969728157/10000000000 : ℝ)*X 1 1+(2715159539/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1312_s3_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((1325414409/2500000000 : ℝ)*X 2 0+(678789869/1250000000 : ℝ)*X 2 1+(-984864073/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1312_s3_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((4333304681/10000000000 : ℝ)*X 0 0+(4546618343/10000000000 : ℝ)*X 0 1+(4129577331/10000000000 : ℝ)*X 0 2+(4333304681/10000000000 : ℝ)*X 1 0+(4546618343/10000000000 : ℝ)*X 1 1+(4129577331/10000000000 : ℝ)*X 1 2+(4333304681/10000000000 : ℝ)*X 2 0+(4546618343/10000000000 : ℝ)*X 2 1+(4129577331/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1312_s3_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  simp only [pair0,Pi.add_apply]
  constructor
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (103528410183701054395342293/14687500000000000000000000000000 : ℝ) := by norm_num
    linear_combination (31679849/2000000000000 : ℝ)*(base19) + (863584963/50000000000000 : ℝ)*(base23) + (14828149/20000000000000 : ℝ)*(lower2) + (376798987/100000000000000 : ℝ)*(upper3) + (79403101/100000000000000 : ℝ)*(lower4) + (1825255580945367/50000000000000 : ℝ)*(major0) + (1825255580945367/50000000000000 : ℝ)*(major1) + (1825255580945367/50000000000000 : ℝ)*(major2) + (615444768987663/12500000000000 : ℝ)*(sp0) + (984715339853313/20000000000000 : ℝ)*(sp1) + (492357655608909/10000000000000 : ℝ)*(sp2) + (237742711276641/10000000000000 : ℝ)*(sp3) + (1258209857/6250000000000 : ℝ)*(sp4) + (3338559587/20000000000000 : ℝ)*(sp7) + (1188721902782173/50000000000000 : ℝ)*(f.failure) + (984715656651803/20000000000000 : ℝ)*(f.sum) + (19624172114969/16450000000000000000000000000 : ℝ)*base66 + (5143857132241611733/411250000000000000000000000000000 : ℝ)*base67 + (4202412322866611733/411250000000000000000000000000000 : ℝ)*base69 + (2732947936555361733/411250000000000000000000000000000 : ℝ)*base71 + (66239088611631/16450000000000000000000000000 : ℝ)*base73 + (4179187206949111733/411250000000000000000000000000000 : ℝ)*base75 + (1615450563913388267/411250000000000000000000000000000 : ℝ)*base78 + (4211980565711611733/411250000000000000000000000000000 : ℝ)*base79 + (145243224619631/16450000000000000000000000000 : ℝ)*base81 + (1/100000000000000 : ℝ)*base83 + (1/100000000000000 : ℝ)*base87 + (31907499/5000000000000000000000 : ℝ)*base90 + (31907499/5000000000000000000000 : ℝ)*base92 + (31907499/5000000000000000000000 : ℝ)*base94 + (1/100000000000000 : ℝ)*base96 + hcertificate_margin
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (189341334248963437339838901/58750000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (955766629/100000000000000 : ℝ)*(base19) + (21954897/2000000000000 : ℝ)*(base23) + (94268157/100000000000000 : ℝ)*(upper3) + (4868013/100000000000000 : ℝ)*(lower4) + (50300319/50000000000000 : ℝ)*(upper5) + (3681838264877031/100000000000000 : ℝ)*(major0) + (3681838264877031/100000000000000 : ℝ)*(major1) + (3681838264877031/100000000000000 : ℝ)*(major2) + (16050832249/100000000000000 : ℝ)*(sp1) + (3358321163/20000000000000 : ℝ)*(sp2) + (4965830425496693/100000000000000 : ℝ)*(sp4) + (993162683779563/20000000000000 : ℝ)*(sp5) + (4965812536146027/100000000000000 : ℝ)*(sp6) + (1198922998414829/50000000000000 : ℝ)*(sp7) + (1198922998414829/50000000000000 : ℝ)*(f.failure) + (4965830425496693/100000000000000 : ℝ)*(f.sum) + (3118510184819/4700000000000000000000000000 : ℝ)*base65 + (50506832556850467/117500000000000000000000000000000 : ℝ)*base67 + (845252857278149533/117500000000000000000000000000000 : ℝ)*base70 + (336709163665649533/117500000000000000000000000000000 : ℝ)*base72 + (19817312547919/4700000000000000000000000000 : ℝ)*base73 + (15433756536850467/117500000000000000000000000000000 : ℝ)*base75 + (218604059228149533/117500000000000000000000000000000 : ℝ)*base78 + (107107611043149533/117500000000000000000000000000000 : ℝ)*base80 + (9100126439181/4700000000000000000000000000 : ℝ)*base82 + (1/100000000000000 : ℝ)*base88 + (30191973/5000000000000000000000 : ℝ)*base89 + (30191973/5000000000000000000000 : ℝ)*base91 + (30191973/5000000000000000000000 : ℝ)*base93 + hcertificate_margin
theorem rectangle_w1312_s3 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4271/1024 : ℝ) ≤ p) (hpb : p ≤ (267/64 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (153547737/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (4057/25000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (603/6250 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (1343/12500 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (15041/100000 : ℝ)*pair X i i := by
  exact frame_interval_of_base (base_rectangle_w1312_s3 p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 40000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle HlawkaSchatten.DiagonalCutoff6
theorem support_rectangle_w1312_s4_0 (p : ℝ) (hpa : (4271/1024 : ℝ) ≤ p) (hpb : p ≤ (267/64 : ℝ)) (x : Fin 3 → ℝ) :
    (-82792089/400000000 : ℝ)*x 0 + (5417419103/10000000000 : ℝ)*x 1 + (5240719029/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (82792089/400000000 : ℝ)^267 ≤ (12596825045431/100000000000000 : ℝ)^203 := by
    have hnat : (82792089 : ℕ)^267*100000000000000^203 ≤ 12596825045431^203*400000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      82792089 400000000 12596825045431 100000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5417419103/10000000000 : ℝ)^267 ≤ (44654468711119/100000000000000 : ℝ)^203 := by
    have hnat : (5417419103 : ℕ)^267*100000000000000^203 ≤ 44654468711119^203*10000000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5417419103 10000000000 44654468711119 100000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5240719029/10000000000 : ℝ)^267 ≤ (21374353110817/50000000000000 : ℝ)^203 := by
    have hnat : (5240719029 : ℕ)^267*50000000000000^203 ≤ 21374353110817^203*10000000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5240719029 10000000000 21374353110817 50000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (267/64 : ℝ)) 267 203 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-82792089/400000000 : ℝ), (5417419103/10000000000 : ℝ), (5240719029/10000000000 : ℝ)] ![(12596825045431/100000000000000 : ℝ), (44654468711119/100000000000000 : ℝ), (21374353110817/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-82792089/400000000 : ℝ)|^267 ≤ (12596825045431/100000000000000 : ℝ)^203
        have hw : |(-82792089/400000000 : ℝ)|=(82792089/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5417419103/10000000000 : ℝ)|^267 ≤ (44654468711119/100000000000000 : ℝ)^203
        have hw : |(5417419103/10000000000 : ℝ)|=(5417419103/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5240719029/10000000000 : ℝ)|^267 ≤ (21374353110817/50000000000000 : ℝ)^203
        have hw : |(5240719029/10000000000 : ℝ)|=(5240719029/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1312_s4_1 (p : ℝ) (hpa : (4271/1024 : ℝ) ≤ p) (hpb : p ≤ (267/64 : ℝ)) (x : Fin 3 → ℝ) :
    (5350298469/10000000000 : ℝ)*x 0 + (-1079959311/5000000000 : ℝ)*x 1 + (5240718941/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5350298469/10000000000 : ℝ)^267 ≤ (10982052099357/25000000000000 : ℝ)^203 := by
    have hnat : (5350298469 : ℕ)^267*25000000000000^203 ≤ 10982052099357^203*10000000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5350298469 10000000000 10982052099357 25000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1079959311/5000000000 : ℝ)^267 ≤ (13323086311923/100000000000000 : ℝ)^203 := by
    have hnat : (1079959311 : ℕ)^267*100000000000000^203 ≤ 13323086311923^203*5000000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1079959311 5000000000 13323086311923 100000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5240718941/10000000000 : ℝ)^267 ≤ (10687176319377/25000000000000 : ℝ)^203 := by
    have hnat : (5240718941 : ℕ)^267*25000000000000^203 ≤ 10687176319377^203*10000000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5240718941 10000000000 10687176319377 25000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (267/64 : ℝ)) 267 203 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5350298469/10000000000 : ℝ), (-1079959311/5000000000 : ℝ), (5240718941/10000000000 : ℝ)] ![(10982052099357/25000000000000 : ℝ), (13323086311923/100000000000000 : ℝ), (10687176319377/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5350298469/10000000000 : ℝ)|^267 ≤ (10982052099357/25000000000000 : ℝ)^203
        have hw : |(5350298469/10000000000 : ℝ)|=(5350298469/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1079959311/5000000000 : ℝ)|^267 ≤ (13323086311923/100000000000000 : ℝ)^203
        have hw : |(-1079959311/5000000000 : ℝ)|=(1079959311/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5240718941/10000000000 : ℝ)|^267 ≤ (10687176319377/25000000000000 : ℝ)^203
        have hw : |(5240718941/10000000000 : ℝ)|=(5240718941/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1312_s4_2 (p : ℝ) (hpa : (4271/1024 : ℝ) ≤ p) (hpb : p ≤ (267/64 : ℝ)) (x : Fin 3 → ℝ) :
    (2675149057/5000000000 : ℝ)*x 0 + (655089901/1250000000 : ℝ)*x 1 + (-1079959371/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2675149057/5000000000 : ℝ)^267 ≤ (1372756392619/3125000000000 : ℝ)^203 := by
    have hnat : (2675149057 : ℕ)^267*3125000000000^203 ≤ 1372756392619^203*5000000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2675149057 5000000000 1372756392619 3125000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (655089901/1250000000 : ℝ)^267 ≤ (5343588517759/12500000000000 : ℝ)^203 := by
    have hnat : (655089901 : ℕ)^267*12500000000000^203 ≤ 5343588517759^203*1250000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      655089901 1250000000 5343588517759 12500000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1079959371/5000000000 : ℝ)^267 ≤ (6661543642743/50000000000000 : ℝ)^203 := by
    have hnat : (1079959371 : ℕ)^267*50000000000000^203 ≤ 6661543642743^203*5000000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1079959371 5000000000 6661543642743 50000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (267/64 : ℝ)) 267 203 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2675149057/5000000000 : ℝ), (655089901/1250000000 : ℝ), (-1079959371/5000000000 : ℝ)] ![(1372756392619/3125000000000 : ℝ), (5343588517759/12500000000000 : ℝ), (6661543642743/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2675149057/5000000000 : ℝ)|^267 ≤ (1372756392619/3125000000000 : ℝ)^203
        have hw : |(2675149057/5000000000 : ℝ)|=(2675149057/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(655089901/1250000000 : ℝ)|^267 ≤ (5343588517759/12500000000000 : ℝ)^203
        have hw : |(655089901/1250000000 : ℝ)|=(655089901/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1079959371/5000000000 : ℝ)|^267 ≤ (6661543642743/50000000000000 : ℝ)^203
        have hw : |(-1079959371/5000000000 : ℝ)|=(1079959371/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1312_s4_3 (p : ℝ) (hpa : (4271/1024 : ℝ) ≤ p) (hpb : p ≤ (267/64 : ℝ)) (x : Fin 3 → ℝ) :
    (2167152059/5000000000 : ℝ)*x 0 + (32460883/78125000 : ℝ)*x 1 + (4520930739/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2167152059/5000000000 : ℝ)^267 ≤ (16650244607297/50000000000000 : ℝ)^203 := by
    have hnat : (2167152059 : ℕ)^267*50000000000000^203 ≤ 16650244607297^203*5000000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2167152059 5000000000 16650244607297 50000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (32460883/78125000 : ℝ)^267 ≤ (6300087710353/20000000000000 : ℝ)^203 := by
    have hnat : (32460883 : ℕ)^267*20000000000000^203 ≤ 6300087710353^203*78125000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      32460883 78125000 6300087710353 20000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4520930739/10000000000 : ℝ)^267 ≤ (4399884026809/12500000000000 : ℝ)^203 := by
    have hnat : (4520930739 : ℕ)^267*12500000000000^203 ≤ 4399884026809^203*10000000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4520930739 10000000000 4399884026809 12500000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (267/64 : ℝ)) 267 203 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2167152059/5000000000 : ℝ), (32460883/78125000 : ℝ), (4520930739/10000000000 : ℝ)] ![(16650244607297/50000000000000 : ℝ), (6300087710353/20000000000000 : ℝ), (4399884026809/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2167152059/5000000000 : ℝ)|^267 ≤ (16650244607297/50000000000000 : ℝ)^203
        have hw : |(2167152059/5000000000 : ℝ)|=(2167152059/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(32460883/78125000 : ℝ)|^267 ≤ (6300087710353/20000000000000 : ℝ)^203
        have hw : |(32460883/78125000 : ℝ)|=(32460883/78125000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4520930739/10000000000 : ℝ)|^267 ≤ (4399884026809/12500000000000 : ℝ)^203
        have hw : |(4520930739/10000000000 : ℝ)|=(4520930739/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1312_s4_4 (p : ℝ) (hpa : (4271/1024 : ℝ) ≤ p) (hpb : p ≤ (267/64 : ℝ)) (x : Fin 3 → ℝ) :
    (-129363517/625000000 : ℝ)*x 0 + (5241372717/10000000000 : ℝ)*x 1 + (2708380909/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (129363517/625000000 : ℝ)^267 ≤ (3149234372049/25000000000000 : ℝ)^203 := by
    have hnat : (129363517 : ℕ)^267*25000000000000^203 ≤ 3149234372049^203*625000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      129363517 625000000 3149234372049 25000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5241372717/10000000000 : ℝ)^267 ≤ (42755719585539/100000000000000 : ℝ)^203 := by
    have hnat : (5241372717 : ℕ)^267*100000000000000^203 ≤ 42755719585539^203*10000000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5241372717 10000000000 42755719585539 100000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2708380909/5000000000 : ℝ)^267 ≤ (44647342919303/100000000000000 : ℝ)^203 := by
    have hnat : (2708380909 : ℕ)^267*100000000000000^203 ≤ 44647342919303^203*5000000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2708380909 5000000000 44647342919303 100000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (267/64 : ℝ)) 267 203 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-129363517/625000000 : ℝ), (5241372717/10000000000 : ℝ), (2708380909/5000000000 : ℝ)] ![(3149234372049/25000000000000 : ℝ), (42755719585539/100000000000000 : ℝ), (44647342919303/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-129363517/625000000 : ℝ)|^267 ≤ (3149234372049/25000000000000 : ℝ)^203
        have hw : |(-129363517/625000000 : ℝ)|=(129363517/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5241372717/10000000000 : ℝ)|^267 ≤ (42755719585539/100000000000000 : ℝ)^203
        have hw : |(5241372717/10000000000 : ℝ)|=(5241372717/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2708380909/5000000000 : ℝ)|^267 ≤ (44647342919303/100000000000000 : ℝ)^203
        have hw : |(2708380909/5000000000 : ℝ)|=(2708380909/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1312_s4_5 (p : ℝ) (hpa : (4271/1024 : ℝ) ≤ p) (hpb : p ≤ (267/64 : ℝ)) (x : Fin 3 → ℝ) :
    (5304946421/10000000000 : ℝ)*x 0 + (-991937889/5000000000 : ℝ)*x 1 + (677095183/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5304946421/10000000000 : ℝ)^267 ≤ (10859777627869/25000000000000 : ℝ)^203 := by
    have hnat : (5304946421 : ℕ)^267*25000000000000^203 ≤ 10859777627869^203*10000000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5304946421 10000000000 10859777627869 25000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (991937889/5000000000 : ℝ)^267 ≤ (1191355038787/10000000000000 : ℝ)^203 := by
    have hnat : (991937889 : ℕ)^267*10000000000000^203 ≤ 1191355038787^203*5000000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      991937889 5000000000 1191355038787 10000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (677095183/1250000000 : ℝ)^267 ≤ (44647339081573/100000000000000 : ℝ)^203 := by
    have hnat : (677095183 : ℕ)^267*100000000000000^203 ≤ 44647339081573^203*1250000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      677095183 1250000000 44647339081573 100000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (267/64 : ℝ)) 267 203 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5304946421/10000000000 : ℝ), (-991937889/5000000000 : ℝ), (677095183/1250000000 : ℝ)] ![(10859777627869/25000000000000 : ℝ), (1191355038787/10000000000000 : ℝ), (44647339081573/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5304946421/10000000000 : ℝ)|^267 ≤ (10859777627869/25000000000000 : ℝ)^203
        have hw : |(5304946421/10000000000 : ℝ)|=(5304946421/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-991937889/5000000000 : ℝ)|^267 ≤ (1191355038787/10000000000000 : ℝ)^203
        have hw : |(-991937889/5000000000 : ℝ)|=(991937889/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(677095183/1250000000 : ℝ)|^267 ≤ (44647339081573/100000000000000 : ℝ)^203
        have hw : |(677095183/1250000000 : ℝ)|=(677095183/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1312_s4_6 (p : ℝ) (hpa : (4271/1024 : ℝ) ≤ p) (hpb : p ≤ (267/64 : ℝ)) (x : Fin 3 → ℝ) :
    (5304945757/10000000000 : ℝ)*x 0 + (2708381127/5000000000 : ℝ)*x 1 + (-1983875599/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5304945757/10000000000 : ℝ)^267 ≤ (8687820672041/20000000000000 : ℝ)^203 := by
    have hnat : (5304945757 : ℕ)^267*20000000000000^203 ≤ 8687820672041^203*10000000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5304945757 10000000000 8687820672041 20000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2708381127/5000000000 : ℝ)^267 ≤ (22323673822999/50000000000000 : ℝ)^203 := by
    have hnat : (2708381127 : ℕ)^267*50000000000000^203 ≤ 22323673822999^203*5000000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2708381127 5000000000 22323673822999 50000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1983875599/10000000000 : ℝ)^267 ≤ (11913548974047/100000000000000 : ℝ)^203 := by
    have hnat : (1983875599 : ℕ)^267*100000000000000^203 ≤ 11913548974047^203*10000000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1983875599 10000000000 11913548974047 100000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (267/64 : ℝ)) 267 203 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5304945757/10000000000 : ℝ), (2708381127/5000000000 : ℝ), (-1983875599/10000000000 : ℝ)] ![(8687820672041/20000000000000 : ℝ), (22323673822999/50000000000000 : ℝ), (11913548974047/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5304945757/10000000000 : ℝ)|^267 ≤ (8687820672041/20000000000000 : ℝ)^203
        have hw : |(5304945757/10000000000 : ℝ)|=(5304945757/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2708381127/5000000000 : ℝ)|^267 ≤ (22323673822999/50000000000000 : ℝ)^203
        have hw : |(2708381127/5000000000 : ℝ)|=(2708381127/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1983875599/10000000000 : ℝ)|^267 ≤ (11913548974047/100000000000000 : ℝ)^203
        have hw : |(-1983875599/10000000000 : ℝ)|=(1983875599/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1312_s4_7 (p : ℝ) (hpa : (4271/1024 : ℝ) ≤ p) (hpb : p ≤ (267/64 : ℝ)) (x : Fin 3 → ℝ) :
    (866866549/2000000000 : ℝ)*x 0 + (451957751/1000000000 : ℝ)*x 1 + (2078176801/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (866866549/2000000000 : ℝ)^267 ≤ (8325194624371/25000000000000 : ℝ)^203 := by
    have hnat : (866866549 : ℕ)^267*25000000000000^203 ≤ 8325194624371^203*2000000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      866866549 2000000000 8325194624371 25000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (451957751/1000000000 : ℝ)^267 ≤ (35185215208993/100000000000000 : ℝ)^203 := by
    have hnat : (451957751 : ℕ)^267*100000000000000^203 ≤ 35185215208993^203*1000000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      451957751 1000000000 35185215208993 100000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2078176801/5000000000 : ℝ)^267 ≤ (393925078597/1250000000000 : ℝ)^203 := by
    have hnat : (2078176801 : ℕ)^267*1250000000000^203 ≤ 393925078597^203*5000000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2078176801 5000000000 393925078597 1250000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (267/64 : ℝ)) 267 203 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(866866549/2000000000 : ℝ), (451957751/1000000000 : ℝ), (2078176801/5000000000 : ℝ)] ![(8325194624371/25000000000000 : ℝ), (35185215208993/100000000000000 : ℝ), (393925078597/1250000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(866866549/2000000000 : ℝ)|^267 ≤ (8325194624371/25000000000000 : ℝ)^203
        have hw : |(866866549/2000000000 : ℝ)|=(866866549/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(451957751/1000000000 : ℝ)|^267 ≤ (35185215208993/100000000000000 : ℝ)^203
        have hw : |(451957751/1000000000 : ℝ)|=(451957751/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2078176801/5000000000 : ℝ)|^267 ≤ (393925078597/1250000000000 : ℝ)^203
        have hw : |(2078176801/5000000000 : ℝ)|=(2078176801/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1312_s4 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4271/1024 : ℝ) ≤ p) (hpb : p ≤ (267/64 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (153547737/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (15041/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (1343/12500 : ℝ)*pair X i i ≤ pair X i h) :
    (5507/50000 : ℝ)*pair X 0 0 ≤ pair X 0 1 ∧ pair X 0 1 ≤ (7377/50000 : ℝ)*pair X 0 0 := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (15041/100000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (1343/12500 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (15041/100000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (1343/12500 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (15041/100000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (1343/12500 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (15041/100000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (1343/12500 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (15041/100000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (1343/12500 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (15041/100000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (1343/12500 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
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
  have hpowlo : (1343/12500 : ℝ) ^ (4271/1024 : ℝ) ≤ (9101055898171409/100000000000000000000 : ℝ) := by
    have hpowers : (1343/12500 : ℝ)^4271 ≤ (9101055898171409/100000000000000000000 : ℝ)^1024 := by
      have hnat : (1343 : ℕ)^4271*100000000000000000000^1024 ≤ 9101055898171409^1024*12500^4271 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        1343 12500 9101055898171409 100000000000000000000 4271 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (1343/12500 : ℝ)) (X := (9101055898171409/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 4271 1024 (by norm_num) hpowers
    exact h
  have hpowhi : (15041/100000 : ℝ) ^ (4271/1024 : ℝ) ≤ (3702582298401629/10000000000000000000 : ℝ) := by
    have hpowers : (15041/100000 : ℝ)^4271 ≤ (3702582298401629/10000000000000000000 : ℝ)^1024 := by
      have hnat : (15041 : ℕ)^4271*10000000000000000000^1024 ≤ 3702582298401629^1024*100000^4271 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        15041 100000 3702582298401629 10000000000000000000 4271 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (15041/100000 : ℝ)) (X := (3702582298401629/10000000000000000000 : ℝ)) (by norm_num) (by norm_num) 4271 1024 (by norm_num) hpowers
    exact h
  have hcorner00 : (50009101055898171409/50000000000000000000 : ℝ) ≤ (10000436377264901/10000000000000000 : ℝ) ^ (4271/1024 : ℝ) := by
    have hpowers : (50009101055898171409/50000000000000000000 : ℝ)^1024 ≤ (10000436377264901/10000000000000000 : ℝ)^4271 := by
      have hnat : (50009101055898171409 : ℕ)^1024*10000000000000000^4271 ≤ 10000436377264901^4271*50000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50009101055898171409 50000000000000000000 10000436377264901 10000000000000000 1024 4271 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10000436377264901/10000000000000000 : ℝ)) (X := (50009101055898171409/50000000000000000000 : ℝ)) (by norm_num) 4271 1024 (by norm_num) hpowers
    exact h
  have hcorner10 : (100046126878882187699/100000000000000000000 : ℝ) ≤ (10001105728033253/10000000000000000 : ℝ) ^ (4271/1024 : ℝ) := by
    have hpowers : (100046126878882187699/100000000000000000000 : ℝ)^1024 ≤ (10001105728033253/10000000000000000 : ℝ)^4271 := by
      have hnat : (100046126878882187699 : ℕ)^1024*10000000000000000^4271 ≤ 10001105728033253^4271*100000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        100046126878882187699 100000000000000000000 10001105728033253 10000000000000000 1024 4271 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10001105728033253/10000000000000000 : ℝ)) (X := (100046126878882187699/100000000000000000000 : ℝ)) (by norm_num) 4271 1024 (by norm_num) hpowers
    exact h
  have hcorner11 : (5003702582298401629/5000000000000000000 : ℝ) ≤ (2000355015760321/2000000000000000 : ℝ) ^ (4271/1024 : ℝ) := by
    have hpowers : (5003702582298401629/5000000000000000000 : ℝ)^1024 ≤ (2000355015760321/2000000000000000 : ℝ)^4271 := by
      have hnat : (5003702582298401629 : ℕ)^1024*2000000000000000^4271 ≤ 2000355015760321^4271*5000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        5003702582298401629 5000000000000000000 2000355015760321 2000000000000000 1024 4271 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2000355015760321/2000000000000000 : ℝ)) (X := (5003702582298401629/5000000000000000000 : ℝ)) (by norm_num) 4271 1024 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(9101055898171409/100000000000000000000 : ℝ) ≤ ((42957492103796931821/42970000000000000000 : ℝ)+2*(20917211511/13428125000000 : ℝ)*(1343/12500 : ℝ))^(4271/1024 : ℝ) := by
    rw [show (42957492103796931821/42970000000000000000 : ℝ)+2*(20917211511/13428125000000 : ℝ)*(1343/12500 : ℝ)=(10000436377264901/10000000000000000 : ℝ) by norm_num, show 1+2*(9101055898171409/100000000000000000000 : ℝ)=(50009101055898171409/50000000000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(3702582298401629/10000000000000000000 : ℝ)+(9101055898171409/100000000000000000000 : ℝ) ≤ ((42957492103796931821/42970000000000000000 : ℝ)+(20917211511/13428125000000 : ℝ)*((15041/100000 : ℝ)+(1343/12500 : ℝ)))^(4271/1024 : ℝ) := by
    rw [show (42957492103796931821/42970000000000000000 : ℝ)+(20917211511/13428125000000 : ℝ)*((15041/100000 : ℝ)+(1343/12500 : ℝ))=(10001105728033253/10000000000000000 : ℝ) by norm_num, show 1+(3702582298401629/10000000000000000000 : ℝ)+(9101055898171409/100000000000000000000 : ℝ)=(100046126878882187699/100000000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(3702582298401629/10000000000000000000 : ℝ) ≤ ((42957492103796931821/42970000000000000000 : ℝ)+2*(20917211511/13428125000000 : ℝ)*(15041/100000 : ℝ))^(4271/1024 : ℝ) := by
    rw [show (42957492103796931821/42970000000000000000 : ℝ)+2*(20917211511/13428125000000 : ℝ)*(15041/100000 : ℝ)=(2000355015760321/2000000000000000 : ℝ) by norm_num, show 1+2*(3702582298401629/10000000000000000000 : ℝ)=(5003702582298401629/5000000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (42957492103796931821/42970000000000000000 : ℝ)*(X 1 0+X 2 0)+(20917211511/13428125000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4271/1024 : ℝ)) (lo := (1343/12500 : ℝ)) (hi := (15041/100000 : ℝ)) (c := (42957492103796931821/42970000000000000000 : ℝ)) (alpha := (20917211511/13428125000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (42957492103796931821/42970000000000000000 : ℝ)*(X 0 1+X 2 1)+(20917211511/13428125000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4271/1024 : ℝ)) (lo := (1343/12500 : ℝ)) (hi := (15041/100000 : ℝ)) (c := (42957492103796931821/42970000000000000000 : ℝ)) (alpha := (20917211511/13428125000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (42957492103796931821/42970000000000000000 : ℝ)*(X 0 2+X 1 2)+(20917211511/13428125000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4271/1024 : ℝ)) (lo := (1343/12500 : ℝ)) (hi := (15041/100000 : ℝ)) (c := (42957492103796931821/42970000000000000000 : ℝ)) (alpha := (20917211511/13428125000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-82792089/400000000 : ℝ)*X 0 0+(5417419103/10000000000 : ℝ)*X 0 1+(5240719029/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1312_s4_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((5350298469/10000000000 : ℝ)*X 1 0+(-1079959311/5000000000 : ℝ)*X 1 1+(5240718941/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1312_s4_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((2675149057/5000000000 : ℝ)*X 2 0+(655089901/1250000000 : ℝ)*X 2 1+(-1079959371/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1312_s4_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((2167152059/5000000000 : ℝ)*X 0 0+(32460883/78125000 : ℝ)*X 0 1+(4520930739/10000000000 : ℝ)*X 0 2+(2167152059/5000000000 : ℝ)*X 1 0+(32460883/78125000 : ℝ)*X 1 1+(4520930739/10000000000 : ℝ)*X 1 2+(2167152059/5000000000 : ℝ)*X 2 0+(32460883/78125000 : ℝ)*X 2 1+(4520930739/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1312_s4_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-129363517/625000000 : ℝ)*X 0 0+(5241372717/10000000000 : ℝ)*X 0 1+(2708380909/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1312_s4_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((5304946421/10000000000 : ℝ)*X 1 0+(-991937889/5000000000 : ℝ)*X 1 1+(677095183/1250000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1312_s4_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((5304945757/10000000000 : ℝ)*X 2 0+(2708381127/5000000000 : ℝ)*X 2 1+(-1983875599/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1312_s4_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((866866549/2000000000 : ℝ)*X 0 0+(451957751/1000000000 : ℝ)*X 0 1+(2078176801/5000000000 : ℝ)*X 0 2+(866866549/2000000000 : ℝ)*X 1 0+(451957751/1000000000 : ℝ)*X 1 1+(2078176801/5000000000 : ℝ)*X 1 2+(866866549/2000000000 : ℝ)*X 2 0+(451957751/1000000000 : ℝ)*X 2 1+(2078176801/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1312_s4_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  simp only [pair0,Pi.add_apply]
  constructor
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (8855051842483529640935329401/1074250000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (327137839/25000000000000 : ℝ)*(base19) + (58661689/6250000000000 : ℝ)*(base23) + (111865011/100000000000000 : ℝ)*(lower2) + (203759143/100000000000000 : ℝ)*(upper3) + (57415133/50000000000000 : ℝ)*(lower4) + (2098022251532891/50000000000000 : ℝ)*(major0) + (2098022251532891/50000000000000 : ℝ)*(major1) + (2098022251532891/50000000000000 : ℝ)*(major2) + (2829669064865979/50000000000000 : ℝ)*(sp0) + (2829678897099467/50000000000000 : ℝ)*(sp1) + (2829679082081633/50000000000000 : ℝ)*(sp2) + (1366358371713891/50000000000000 : ℝ)*(sp3) + (5243254583/25000000000000 : ℝ)*(sp4) + (12885186531/100000000000000 : ℝ)*(sp7) + (2732729628614313/100000000000000 : ℝ)*(f.failure) + (565935910275029/10000000000000 : ℝ)*(f.sum) + (108726099251019/21485000000000000000000000000 : ℝ)*base65 + (39506370228473224511/2148500000000000000000000000000000 : ℝ)*base67 + (48961167565606224511/2148500000000000000000000000000000 : ℝ)*base69 + (50701680308754724511/2148500000000000000000000000000000 : ℝ)*base71 + (39597328944643/10742500000000000000000000000 : ℝ)*base74 + (24502358812010224511/2148500000000000000000000000000000 : ℝ)*base75 + (48969455883471724511/2148500000000000000000000000000000 : ℝ)*base77 + (28012385924388224511/2148500000000000000000000000000000 : ℝ)*base79 + (2887995849479/5371250000000000000000000000 : ℝ)*base82 + (6959681/10000000000000000000000 : ℝ)*base89 + (6959681/10000000000000000000000 : ℝ)*base91 + (6959681/10000000000000000000000 : ℝ)*base93 + hcertificate_margin
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (8830514628182872037916810099/1074250000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (382713861/20000000000000 : ℝ)*(base19) + (752058011/50000000000000 : ℝ)*(base23) + (244443347/100000000000000 : ℝ)*(upper3) + (25033819/25000000000000 : ℝ)*(lower4) + (750981/12500000000000 : ℝ)*(upper5) + (2113679286034827/50000000000000 : ℝ)*(major0) + (2113679286034827/50000000000000 : ℝ)*(major1) + (2113679286034827/50000000000000 : ℝ)*(major2) + (24468787003/100000000000000 : ℝ)*(sp1) + (7594252347/20000000000000 : ℝ)*(sp2) + (570159353880801/10000000000000 : ℝ)*(sp4) + (2850783578225851/50000000000000 : ℝ)*(sp5) + (5701554063430253/100000000000000 : ℝ)*(sp6) + (68828083283143/2500000000000 : ℝ)*(sp7) + (68828083283143/2500000000000 : ℝ)*(f.failure) + (570159353880801/10000000000000 : ℝ)*(f.sum) + (14023439173699/2685625000000000000000000000 : ℝ)*base66 + (6003343620115929967/2148500000000000000000000000000000 : ℝ)*base67 + (928759939509070033/2148500000000000000000000000000000 : ℝ)*base70 + (10733552977765570033/2148500000000000000000000000000000 : ℝ)*base72 + (47132905669561/10742500000000000000000000000 : ℝ)*base74 + (2321977772897429967/2148500000000000000000000000000000 : ℝ)*base75 + (5452392289977429967/2148500000000000000000000000000000 : ℝ)*base77 + (9211241099773929967/2148500000000000000000000000000000 : ℝ)*base79 + (110113068811447/21485000000000000000000000000 : ℝ)*base82 + (2897391/250000000000000000000 : ℝ)*base89 + (2897391/250000000000000000000 : ℝ)*base91 + (2897391/250000000000000000000 : ℝ)*base93 + hcertificate_margin
theorem rectangle_w1312_s4 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4271/1024 : ℝ) ≤ p) (hpb : p ≤ (267/64 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (153547737/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (15041/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (1343/12500 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (5507/50000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (7377/50000 : ℝ)*pair X i i := by
  exact frame_interval_of_base (base_rectangle_w1312_s4 p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 40000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle HlawkaSchatten.DiagonalCutoff6
theorem support_rectangle_w1312_s5_0 (p : ℝ) (hpa : (4271/1024 : ℝ) ≤ p) (hpb : p ≤ (267/64 : ℝ)) (x : Fin 3 → ℝ) :
    (-2070111969/10000000000 : ℝ)*x 0 + (5414761511/10000000000 : ℝ)*x 1 + (81924579/156250000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2070111969/10000000000 : ℝ)^267 ≤ (6299652262741/50000000000000 : ℝ)^203 := by
    have hnat : (2070111969 : ℕ)^267*50000000000000^203 ≤ 6299652262741^203*10000000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2070111969 10000000000 6299652262741 50000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5414761511/10000000000 : ℝ)^267 ≤ (44625658765813/100000000000000 : ℝ)^203 := by
    have hnat : (5414761511 : ℕ)^267*100000000000000^203 ≤ 44625658765813^203*10000000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5414761511 10000000000 44625658765813 100000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (81924579/156250000 : ℝ)^267 ≤ (42775036697723/100000000000000 : ℝ)^203 := by
    have hnat : (81924579 : ℕ)^267*100000000000000^203 ≤ 42775036697723^203*156250000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      81924579 156250000 42775036697723 100000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (267/64 : ℝ)) 267 203 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-2070111969/10000000000 : ℝ), (5414761511/10000000000 : ℝ), (81924579/156250000 : ℝ)] ![(6299652262741/50000000000000 : ℝ), (44625658765813/100000000000000 : ℝ), (42775036697723/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-2070111969/10000000000 : ℝ)|^267 ≤ (6299652262741/50000000000000 : ℝ)^203
        have hw : |(-2070111969/10000000000 : ℝ)|=(2070111969/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5414761511/10000000000 : ℝ)|^267 ≤ (44625658765813/100000000000000 : ℝ)^203
        have hw : |(5414761511/10000000000 : ℝ)|=(5414761511/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(81924579/156250000 : ℝ)|^267 ≤ (42775036697723/100000000000000 : ℝ)^203
        have hw : |(81924579/156250000 : ℝ)|=(81924579/156250000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1312_s5_1 (p : ℝ) (hpa : (4271/1024 : ℝ) ≤ p) (hpb : p ≤ (267/64 : ℝ)) (x : Fin 3 → ℝ) :
    (2674811339/5000000000 : ℝ)*x 0 + (-2157572281/10000000000 : ℝ)*x 1 + (1048634591/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2674811339/5000000000 : ℝ)^267 ≤ (10980227680849/25000000000000 : ℝ)^203 := by
    have hnat : (2674811339 : ℕ)^267*25000000000000^203 ≤ 10980227680849^203*5000000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2674811339 5000000000 10980227680849 25000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2157572281/10000000000 : ℝ)^267 ≤ (532162146213/4000000000000 : ℝ)^203 := by
    have hnat : (2157572281 : ℕ)^267*4000000000000^203 ≤ 532162146213^203*10000000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2157572281 10000000000 532162146213 4000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1048634591/2000000000 : ℝ)^267 ≤ (10693758903491/25000000000000 : ℝ)^203 := by
    have hnat : (1048634591 : ℕ)^267*25000000000000^203 ≤ 10693758903491^203*2000000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1048634591 2000000000 10693758903491 25000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (267/64 : ℝ)) 267 203 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2674811339/5000000000 : ℝ), (-2157572281/10000000000 : ℝ), (1048634591/2000000000 : ℝ)] ![(10980227680849/25000000000000 : ℝ), (532162146213/4000000000000 : ℝ), (10693758903491/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2674811339/5000000000 : ℝ)|^267 ≤ (10980227680849/25000000000000 : ℝ)^203
        have hw : |(2674811339/5000000000 : ℝ)|=(2674811339/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2157572281/10000000000 : ℝ)|^267 ≤ (532162146213/4000000000000 : ℝ)^203
        have hw : |(-2157572281/10000000000 : ℝ)|=(2157572281/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1048634591/2000000000 : ℝ)|^267 ≤ (10693758903491/25000000000000 : ℝ)^203
        have hw : |(1048634591/2000000000 : ℝ)|=(1048634591/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1312_s5_2 (p : ℝ) (hpa : (4271/1024 : ℝ) ≤ p) (hpb : p ≤ (267/64 : ℝ)) (x : Fin 3 → ℝ) :
    (83587859/156250000 : ℝ)*x 0 + (1310793203/2500000000 : ℝ)*x 1 + (-269696509/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (83587859/156250000 : ℝ)^267 ≤ (43920913941349/100000000000000 : ℝ)^203 := by
    have hnat : (83587859 : ℕ)^267*100000000000000^203 ≤ 43920913941349^203*156250000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      83587859 156250000 43920913941349 100000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1310793203/2500000000 : ℝ)^267 ≤ (10693758519883/25000000000000 : ℝ)^203 := by
    have hnat : (1310793203 : ℕ)^267*25000000000000^203 ≤ 10693758519883^203*2500000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1310793203 2500000000 10693758519883 25000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (269696509/1250000000 : ℝ)^267 ≤ (2660810392057/20000000000000 : ℝ)^203 := by
    have hnat : (269696509 : ℕ)^267*20000000000000^203 ≤ 2660810392057^203*1250000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      269696509 1250000000 2660810392057 20000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (267/64 : ℝ)) 267 203 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(83587859/156250000 : ℝ), (1310793203/2500000000 : ℝ), (-269696509/1250000000 : ℝ)] ![(43920913941349/100000000000000 : ℝ), (10693758519883/25000000000000 : ℝ), (2660810392057/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(83587859/156250000 : ℝ)|^267 ≤ (43920913941349/100000000000000 : ℝ)^203
        have hw : |(83587859/156250000 : ℝ)|=(83587859/156250000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1310793203/2500000000 : ℝ)|^267 ≤ (10693758519883/25000000000000 : ℝ)^203
        have hw : |(1310793203/2500000000 : ℝ)|=(1310793203/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-269696509/1250000000 : ℝ)|^267 ≤ (2660810392057/20000000000000 : ℝ)^203
        have hw : |(-269696509/1250000000 : ℝ)|=(269696509/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1312_s5_3 (p : ℝ) (hpa : (4271/1024 : ℝ) ≤ p) (hpb : p ≤ (267/64 : ℝ)) (x : Fin 3 → ℝ) :
    (4334489309/10000000000 : ℝ)*x 0 + (520032821/1250000000 : ℝ)*x 1 + (141112963/312500000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4334489309/10000000000 : ℝ)^267 ≤ (16651180312971/50000000000000 : ℝ)^203 := by
    have hnat : (4334489309 : ℕ)^267*50000000000000^203 ≤ 16651180312971^203*10000000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4334489309 10000000000 16651180312971 50000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (520032821/1250000000 : ℝ)^267 ≤ (31552994436347/100000000000000 : ℝ)^203 := by
    have hnat : (520032821 : ℕ)^267*100000000000000^203 ≤ 31552994436347^203*1250000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      520032821 1250000000 31552994436347 100000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (141112963/312500000 : ℝ)^267 ≤ (8786161230203/25000000000000 : ℝ)^203 := by
    have hnat : (141112963 : ℕ)^267*25000000000000^203 ≤ 8786161230203^203*312500000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      141112963 312500000 8786161230203 25000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (267/64 : ℝ)) 267 203 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4334489309/10000000000 : ℝ), (520032821/1250000000 : ℝ), (141112963/312500000 : ℝ)] ![(16651180312971/50000000000000 : ℝ), (31552994436347/100000000000000 : ℝ), (8786161230203/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4334489309/10000000000 : ℝ)|^267 ≤ (16651180312971/50000000000000 : ℝ)^203
        have hw : |(4334489309/10000000000 : ℝ)|=(4334489309/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(520032821/1250000000 : ℝ)|^267 ≤ (31552994436347/100000000000000 : ℝ)^203
        have hw : |(520032821/1250000000 : ℝ)|=(520032821/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(141112963/312500000 : ℝ)|^267 ≤ (8786161230203/25000000000000 : ℝ)^203
        have hw : |(141112963/312500000 : ℝ)|=(141112963/312500000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1312_s5_4 (p : ℝ) (hpa : (4271/1024 : ℝ) ≤ p) (hpb : p ≤ (267/64 : ℝ)) (x : Fin 3 → ℝ) :
    (-517531359/2500000000 : ℝ)*x 0 + (1310947339/2500000000 : ℝ)*x 1 + (1353535367/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (517531359/2500000000 : ℝ)^267 ≤ (3149853082643/25000000000000 : ℝ)^203 := by
    have hnat : (517531359 : ℕ)^267*25000000000000^203 ≤ 3149853082643^203*2500000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      517531359 2500000000 3149853082643 25000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1310947339/2500000000 : ℝ)^267 ≤ (42781649897409/100000000000000 : ℝ)^203 := by
    have hnat : (1310947339 : ℕ)^267*100000000000000^203 ≤ 42781649897409^203*2500000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1310947339 2500000000 42781649897409 100000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1353535367/2500000000 : ℝ)^267 ≤ (44618937756461/100000000000000 : ℝ)^203 := by
    have hnat : (1353535367 : ℕ)^267*100000000000000^203 ≤ 44618937756461^203*2500000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1353535367 2500000000 44618937756461 100000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (267/64 : ℝ)) 267 203 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-517531359/2500000000 : ℝ), (1310947339/2500000000 : ℝ), (1353535367/2500000000 : ℝ)] ![(3149853082643/25000000000000 : ℝ), (42781649897409/100000000000000 : ℝ), (44618937756461/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-517531359/2500000000 : ℝ)|^267 ≤ (3149853082643/25000000000000 : ℝ)^203
        have hw : |(-517531359/2500000000 : ℝ)|=(517531359/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1310947339/2500000000 : ℝ)|^267 ≤ (42781649897409/100000000000000 : ℝ)^203
        have hw : |(1310947339/2500000000 : ℝ)|=(1310947339/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1353535367/2500000000 : ℝ)|^267 ≤ (44618937756461/100000000000000 : ℝ)^203
        have hw : |(1353535367/2500000000 : ℝ)|=(1353535367/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1312_s5_5 (p : ℝ) (hpa : (4271/1024 : ℝ) ≤ p) (hpb : p ≤ (267/64 : ℝ)) (x : Fin 3 → ℝ) :
    (2652791253/5000000000 : ℝ)*x 0 + (-1986603231/10000000000 : ℝ)*x 1 + (676767721/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2652791253/5000000000 : ℝ)^267 ≤ (8689192253521/20000000000000 : ℝ)^203 := by
    have hnat : (2652791253 : ℕ)^267*20000000000000^203 ≤ 8689192253521^203*5000000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2652791253 5000000000 8689192253521 20000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1986603231/10000000000 : ℝ)^267 ≤ (11935097710283/100000000000000 : ℝ)^203 := by
    have hnat : (1986603231 : ℕ)^267*100000000000000^203 ≤ 11935097710283^203*10000000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1986603231 10000000000 11935097710283 100000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (676767721/1250000000 : ℝ)^267 ≤ (22309470504139/50000000000000 : ℝ)^203 := by
    have hnat : (676767721 : ℕ)^267*50000000000000^203 ≤ 22309470504139^203*1250000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      676767721 1250000000 22309470504139 50000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (267/64 : ℝ)) 267 203 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2652791253/5000000000 : ℝ), (-1986603231/10000000000 : ℝ), (676767721/1250000000 : ℝ)] ![(8689192253521/20000000000000 : ℝ), (11935097710283/100000000000000 : ℝ), (22309470504139/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2652791253/5000000000 : ℝ)|^267 ≤ (8689192253521/20000000000000 : ℝ)^203
        have hw : |(2652791253/5000000000 : ℝ)|=(2652791253/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1986603231/10000000000 : ℝ)|^267 ≤ (11935097710283/100000000000000 : ℝ)^203
        have hw : |(-1986603231/10000000000 : ℝ)|=(1986603231/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(676767721/1250000000 : ℝ)|^267 ≤ (22309470504139/50000000000000 : ℝ)^203
        have hw : |(676767721/1250000000 : ℝ)|=(676767721/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1312_s5_6 (p : ℝ) (hpa : (4271/1024 : ℝ) ≤ p) (hpb : p ≤ (267/64 : ℝ)) (x : Fin 3 → ℝ) :
    (5305583067/10000000000 : ℝ)*x 0 + (216565671/400000000 : ℝ)*x 1 + (-1986602457/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5305583067/10000000000 : ℝ)^267 ≤ (8689193461959/20000000000000 : ℝ)^203 := by
    have hnat : (5305583067 : ℕ)^267*20000000000000^203 ≤ 8689193461959^203*10000000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5305583067 10000000000 8689193461959 20000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (216565671/400000000 : ℝ)^267 ≤ (44618941084153/100000000000000 : ℝ)^203 := by
    have hnat : (216565671 : ℕ)^267*100000000000000^203 ≤ 44618941084153^203*400000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      216565671 400000000 44618941084153 100000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1986602457/10000000000 : ℝ)^267 ≤ (11935091594233/100000000000000 : ℝ)^203 := by
    have hnat : (1986602457 : ℕ)^267*100000000000000^203 ≤ 11935091594233^203*10000000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1986602457 10000000000 11935091594233 100000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (267/64 : ℝ)) 267 203 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5305583067/10000000000 : ℝ), (216565671/400000000 : ℝ), (-1986602457/10000000000 : ℝ)] ![(8689193461959/20000000000000 : ℝ), (44618941084153/100000000000000 : ℝ), (11935091594233/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5305583067/10000000000 : ℝ)|^267 ≤ (8689193461959/20000000000000 : ℝ)^203
        have hw : |(5305583067/10000000000 : ℝ)|=(5305583067/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(216565671/400000000 : ℝ)|^267 ≤ (44618941084153/100000000000000 : ℝ)^203
        have hw : |(216565671/400000000 : ℝ)|=(216565671/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1986602457/10000000000 : ℝ)|^267 ≤ (11935091594233/100000000000000 : ℝ)^203
        have hw : |(-1986602457/10000000000 : ℝ)|=(1986602457/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1312_s5_7 (p : ℝ) (hpa : (4271/1024 : ℝ) ≤ p) (hpb : p ≤ (267/64 : ℝ)) (x : Fin 3 → ℝ) :
    (2167257869/5000000000 : ℝ)*x 0 + (2257169323/5000000000 : ℝ)*x 1 + (1040386313/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2167257869/5000000000 : ℝ)^267 ≤ (8325656925269/25000000000000 : ℝ)^203 := by
    have hnat : (2167257869 : ℕ)^267*25000000000000^203 ≤ 8325656925269^203*5000000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2167257869 5000000000 8325656925269 25000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2257169323/5000000000 : ℝ)^267 ≤ (8782895452013/25000000000000 : ℝ)^203 := by
    have hnat : (2257169323 : ℕ)^267*25000000000000^203 ≤ 8782895452013^203*5000000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2257169323 5000000000 8782895452013 25000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1040386313/2500000000 : ℝ)^267 ≤ (394572381049/1250000000000 : ℝ)^203 := by
    have hnat : (1040386313 : ℕ)^267*1250000000000^203 ≤ 394572381049^203*2500000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1040386313 2500000000 394572381049 1250000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (267/64 : ℝ)) 267 203 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2167257869/5000000000 : ℝ), (2257169323/5000000000 : ℝ), (1040386313/2500000000 : ℝ)] ![(8325656925269/25000000000000 : ℝ), (8782895452013/25000000000000 : ℝ), (394572381049/1250000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2167257869/5000000000 : ℝ)|^267 ≤ (8325656925269/25000000000000 : ℝ)^203
        have hw : |(2167257869/5000000000 : ℝ)|=(2167257869/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2257169323/5000000000 : ℝ)|^267 ≤ (8782895452013/25000000000000 : ℝ)^203
        have hw : |(2257169323/5000000000 : ℝ)|=(2257169323/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1040386313/2500000000 : ℝ)|^267 ≤ (394572381049/1250000000000 : ℝ)^203
        have hw : |(1040386313/2500000000 : ℝ)|=(1040386313/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1312_s5_8 (p : ℝ) (hpa : (4271/1024 : ℝ) ≤ p) (hpb : p ≤ (267/64 : ℝ)) (x : Fin 3 → ℝ) :
    (-33730733/10000000000 : ℝ)*x 0 + (5582340723/10000000000 : ℝ)*x 1 + (6214754793/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (33730733/10000000000 : ℝ)^267 ≤ (14016002337/25000000000000 : ℝ)^203 := by
    have hnat : (33730733 : ℕ)^267*25000000000000^203 ≤ 14016002337^203*10000000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      33730733 10000000000 14016002337 25000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5582340723/10000000000 : ℝ)^267 ≤ (46450981095561/100000000000000 : ℝ)^203 := by
    have hnat : (5582340723 : ℕ)^267*100000000000000^203 ≤ 46450981095561^203*10000000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5582340723 10000000000 46450981095561 100000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (6214754793/10000000000 : ℝ)^267 ≤ (13373238721149/25000000000000 : ℝ)^203 := by
    have hnat : (6214754793 : ℕ)^267*25000000000000^203 ≤ 13373238721149^203*10000000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6214754793 10000000000 13373238721149 25000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (267/64 : ℝ)) 267 203 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-33730733/10000000000 : ℝ), (5582340723/10000000000 : ℝ), (6214754793/10000000000 : ℝ)] ![(14016002337/25000000000000 : ℝ), (46450981095561/100000000000000 : ℝ), (13373238721149/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-33730733/10000000000 : ℝ)|^267 ≤ (14016002337/25000000000000 : ℝ)^203
        have hw : |(-33730733/10000000000 : ℝ)|=(33730733/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5582340723/10000000000 : ℝ)|^267 ≤ (46450981095561/100000000000000 : ℝ)^203
        have hw : |(5582340723/10000000000 : ℝ)|=(5582340723/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(6214754793/10000000000 : ℝ)|^267 ≤ (13373238721149/25000000000000 : ℝ)^203
        have hw : |(6214754793/10000000000 : ℝ)|=(6214754793/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1312_s5_9 (p : ℝ) (hpa : (4271/1024 : ℝ) ≤ p) (hpb : p ≤ (267/64 : ℝ)) (x : Fin 3 → ℝ) :
    (249547599/2500000000 : ℝ)*x 0 + (-2158470991/5000000000 : ℝ)*x 1 + (1739198697/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (249547599/2500000000 : ℝ)^267 ≤ (2413595342937/50000000000000 : ℝ)^203 := by
    have hnat : (249547599 : ℕ)^267*50000000000000^203 ≤ 2413595342937^203*2500000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      249547599 2500000000 2413595342937 50000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2158470991/5000000000 : ℝ)^267 ≤ (33125151622501/100000000000000 : ℝ)^203 := by
    have hnat : (2158470991 : ℕ)^267*100000000000000^203 ≤ 33125151622501^203*5000000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2158470991 5000000000 33125151622501 100000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1739198697/2500000000 : ℝ)^267 ≤ (62047657680157/100000000000000 : ℝ)^203 := by
    have hnat : (1739198697 : ℕ)^267*100000000000000^203 ≤ 62047657680157^203*2500000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1739198697 2500000000 62047657680157 100000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (267/64 : ℝ)) 267 203 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(249547599/2500000000 : ℝ), (-2158470991/5000000000 : ℝ), (1739198697/2500000000 : ℝ)] ![(2413595342937/50000000000000 : ℝ), (33125151622501/100000000000000 : ℝ), (62047657680157/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(249547599/2500000000 : ℝ)|^267 ≤ (2413595342937/50000000000000 : ℝ)^203
        have hw : |(249547599/2500000000 : ℝ)|=(249547599/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2158470991/5000000000 : ℝ)|^267 ≤ (33125151622501/100000000000000 : ℝ)^203
        have hw : |(-2158470991/5000000000 : ℝ)|=(2158470991/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1739198697/2500000000 : ℝ)|^267 ≤ (62047657680157/100000000000000 : ℝ)^203
        have hw : |(1739198697/2500000000 : ℝ)|=(1739198697/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1312_s5_10 (p : ℝ) (hpa : (4271/1024 : ℝ) ≤ p) (hpb : p ≤ (267/64 : ℝ)) (x : Fin 3 → ℝ) :
    (249548741/2500000000 : ℝ)*x 0 + (278272181/400000000 : ℝ)*x 1 + (-2158463893/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (249548741/2500000000 : ℝ)^267 ≤ (1206804935249/25000000000000 : ℝ)^203 := by
    have hnat : (249548741 : ℕ)^267*25000000000000^203 ≤ 1206804935249^203*2500000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      249548741 2500000000 1206804935249 25000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (278272181/400000000 : ℝ)^267 ≤ (62047771903979/100000000000000 : ℝ)^203 := by
    have hnat : (278272181 : ℕ)^267*100000000000000^203 ≤ 62047771903979^203*400000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      278272181 400000000 62047771903979 100000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2158463893/5000000000 : ℝ)^267 ≤ (33125008350063/100000000000000 : ℝ)^203 := by
    have hnat : (2158463893 : ℕ)^267*100000000000000^203 ≤ 33125008350063^203*5000000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2158463893 5000000000 33125008350063 100000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (267/64 : ℝ)) 267 203 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(249548741/2500000000 : ℝ), (278272181/400000000 : ℝ), (-2158463893/5000000000 : ℝ)] ![(1206804935249/25000000000000 : ℝ), (62047771903979/100000000000000 : ℝ), (33125008350063/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(249548741/2500000000 : ℝ)|^267 ≤ (1206804935249/25000000000000 : ℝ)^203
        have hw : |(249548741/2500000000 : ℝ)|=(249548741/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(278272181/400000000 : ℝ)|^267 ≤ (62047771903979/100000000000000 : ℝ)^203
        have hw : |(278272181/400000000 : ℝ)|=(278272181/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2158463893/5000000000 : ℝ)|^267 ≤ (33125008350063/100000000000000 : ℝ)^203
        have hw : |(-2158463893/5000000000 : ℝ)|=(2158463893/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1312_s5_11 (p : ℝ) (hpa : (4271/1024 : ℝ) ≤ p) (hpb : p ≤ (267/64 : ℝ)) (x : Fin 3 → ℝ) :
    (720525109/5000000000 : ℝ)*x 0 + (1387136819/2500000000 : ℝ)*x 1 + (2774864977/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (720525109/5000000000 : ℝ)^267 ≤ (7824112614591/100000000000000 : ℝ)^203 := by
    have hnat : (720525109 : ℕ)^267*100000000000000^203 ≤ 7824112614591^203*5000000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      720525109 5000000000 7824112614591 100000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1387136819/2500000000 : ℝ)^267 ≤ (23040741986147/50000000000000 : ℝ)^203 := by
    have hnat : (1387136819 : ℕ)^267*50000000000000^203 ≤ 23040741986147^203*2500000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1387136819 2500000000 23040741986147 50000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2774864977/5000000000 : ℝ)^267 ≤ (2304720170331/5000000000000 : ℝ)^203 := by
    have hnat : (2774864977 : ℕ)^267*5000000000000^203 ≤ 2304720170331^203*5000000000^267 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2774864977 5000000000 2304720170331 5000000000000 267 203 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (267/64 : ℝ)) 267 203 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(720525109/5000000000 : ℝ), (1387136819/2500000000 : ℝ), (2774864977/5000000000 : ℝ)] ![(7824112614591/100000000000000 : ℝ), (23040741986147/50000000000000 : ℝ), (2304720170331/5000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(720525109/5000000000 : ℝ)|^267 ≤ (7824112614591/100000000000000 : ℝ)^203
        have hw : |(720525109/5000000000 : ℝ)|=(720525109/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1387136819/2500000000 : ℝ)|^267 ≤ (23040741986147/50000000000000 : ℝ)^203
        have hw : |(1387136819/2500000000 : ℝ)|=(1387136819/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2774864977/5000000000 : ℝ)|^267 ≤ (2304720170331/5000000000000 : ℝ)^203
        have hw : |(2774864977/5000000000 : ℝ)|=(2774864977/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1312_s5 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4271/1024 : ℝ) ≤ p) (hpb : p ≤ (267/64 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (153547737/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (7377/50000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (5507/50000 : ℝ)*pair X i i ≤ pair X i h) :
    (5533/50000 : ℝ)*pair X 0 0 ≤ pair X 0 1 ∧ pair X 0 1 ≤ (7349/50000 : ℝ)*pair X 0 0 := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (7377/50000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (5507/50000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (7377/50000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (5507/50000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (7377/50000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (5507/50000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (7377/50000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (5507/50000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (7377/50000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (5507/50000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (7377/50000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (5507/50000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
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
  have hpowlo : (5507/50000 : ℝ) ^ (4271/1024 : ℝ) ≤ (10093695483450319/100000000000000000000 : ℝ) := by
    have hpowers : (5507/50000 : ℝ)^4271 ≤ (10093695483450319/100000000000000000000 : ℝ)^1024 := by
      have hnat : (5507 : ℕ)^4271*100000000000000000000^1024 ≤ 10093695483450319^1024*50000^4271 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        5507 50000 10093695483450319 100000000000000000000 4271 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (5507/50000 : ℝ)) (X := (10093695483450319/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 4271 1024 (by norm_num) hpowers
    exact h
  have hpowhi : (7377/50000 : ℝ) ^ (4271/1024 : ℝ) ≤ (2135438722614807/6250000000000000000 : ℝ) := by
    have hpowers : (7377/50000 : ℝ)^4271 ≤ (2135438722614807/6250000000000000000 : ℝ)^1024 := by
      have hnat : (7377 : ℕ)^4271*6250000000000000000^1024 ≤ 2135438722614807^1024*50000^4271 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        7377 50000 2135438722614807 6250000000000000000 4271 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (7377/50000 : ℝ)) (X := (2135438722614807/6250000000000000000 : ℝ)) (by norm_num) (by norm_num) 4271 1024 (by norm_num) hpowers
    exact h
  have hcorner00 : (50010093695483450319/50000000000000000000 : ℝ) ≤ (156257562010597/156250000000000 : ℝ) ^ (4271/1024 : ℝ) := by
    have hpowers : (50010093695483450319/50000000000000000000 : ℝ)^1024 ≤ (156257562010597/156250000000000 : ℝ)^4271 := by
      have hnat : (50010093695483450319 : ℕ)^1024*156250000000000^4271 ≤ 156257562010597^4271*50000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50010093695483450319 50000000000000000000 156257562010597 156250000000000 1024 4271 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (156257562010597/156250000000000 : ℝ)) (X := (50010093695483450319/50000000000000000000 : ℝ)) (by norm_num) 4271 1024 (by norm_num) hpowers
    exact h
  have hcorner10 : (100044260715045287231/100000000000000000000 : ℝ) ≤ (10001061000909401/10000000000000000 : ℝ) ^ (4271/1024 : ℝ) := by
    have hpowers : (100044260715045287231/100000000000000000000 : ℝ)^1024 ≤ (10001061000909401/10000000000000000 : ℝ)^4271 := by
      have hnat : (100044260715045287231 : ℕ)^1024*10000000000000000^4271 ≤ 10001061000909401^4271*100000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        100044260715045287231 100000000000000000000 10001061000909401 10000000000000000 1024 4271 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10001061000909401/10000000000000000 : ℝ)) (X := (100044260715045287231/100000000000000000000 : ℝ)) (by norm_num) 4271 1024 (by norm_num) hpowers
    exact h
  have hcorner11 : (3127135438722614807/3125000000000000000 : ℝ) ≤ (5000819016570297/5000000000000000 : ℝ) ^ (4271/1024 : ℝ) := by
    have hpowers : (3127135438722614807/3125000000000000000 : ℝ)^1024 ≤ (5000819016570297/5000000000000000 : ℝ)^4271 := by
      have hnat : (3127135438722614807 : ℕ)^1024*5000000000000000^4271 ≤ 5000819016570297^4271*3125000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        3127135438722614807 3125000000000000000 5000819016570297 5000000000000000 1024 4271 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5000819016570297/5000000000000000 : ℝ)) (X := (3127135438722614807/3125000000000000000 : ℝ)) (by norm_num) 4271 1024 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(10093695483450319/100000000000000000000 : ℝ) ≤ ((849752254019722239/850000000000000000 : ℝ)+2*(52457475563/34000000000000 : ℝ)*(5507/50000 : ℝ))^(4271/1024 : ℝ) := by
    rw [show (849752254019722239/850000000000000000 : ℝ)+2*(52457475563/34000000000000 : ℝ)*(5507/50000 : ℝ)=(156257562010597/156250000000000 : ℝ) by norm_num, show 1+2*(10093695483450319/100000000000000000000 : ℝ)=(50010093695483450319/50000000000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(2135438722614807/6250000000000000000 : ℝ)+(10093695483450319/100000000000000000000 : ℝ) ≤ ((849752254019722239/850000000000000000 : ℝ)+(52457475563/34000000000000 : ℝ)*((7377/50000 : ℝ)+(5507/50000 : ℝ)))^(4271/1024 : ℝ) := by
    rw [show (849752254019722239/850000000000000000 : ℝ)+(52457475563/34000000000000 : ℝ)*((7377/50000 : ℝ)+(5507/50000 : ℝ))=(10001061000909401/10000000000000000 : ℝ) by norm_num, show 1+(2135438722614807/6250000000000000000 : ℝ)+(10093695483450319/100000000000000000000 : ℝ)=(100044260715045287231/100000000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(2135438722614807/6250000000000000000 : ℝ) ≤ ((849752254019722239/850000000000000000 : ℝ)+2*(52457475563/34000000000000 : ℝ)*(7377/50000 : ℝ))^(4271/1024 : ℝ) := by
    rw [show (849752254019722239/850000000000000000 : ℝ)+2*(52457475563/34000000000000 : ℝ)*(7377/50000 : ℝ)=(5000819016570297/5000000000000000 : ℝ) by norm_num, show 1+2*(2135438722614807/6250000000000000000 : ℝ)=(3127135438722614807/3125000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (849752254019722239/850000000000000000 : ℝ)*(X 1 0+X 2 0)+(52457475563/34000000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4271/1024 : ℝ)) (lo := (5507/50000 : ℝ)) (hi := (7377/50000 : ℝ)) (c := (849752254019722239/850000000000000000 : ℝ)) (alpha := (52457475563/34000000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (849752254019722239/850000000000000000 : ℝ)*(X 0 1+X 2 1)+(52457475563/34000000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4271/1024 : ℝ)) (lo := (5507/50000 : ℝ)) (hi := (7377/50000 : ℝ)) (c := (849752254019722239/850000000000000000 : ℝ)) (alpha := (52457475563/34000000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (849752254019722239/850000000000000000 : ℝ)*(X 0 2+X 1 2)+(52457475563/34000000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4271/1024 : ℝ)) (lo := (5507/50000 : ℝ)) (hi := (7377/50000 : ℝ)) (c := (849752254019722239/850000000000000000 : ℝ)) (alpha := (52457475563/34000000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-2070111969/10000000000 : ℝ)*X 0 0+(5414761511/10000000000 : ℝ)*X 0 1+(81924579/156250000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1312_s5_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((2674811339/5000000000 : ℝ)*X 1 0+(-2157572281/10000000000 : ℝ)*X 1 1+(1048634591/2000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1312_s5_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((83587859/156250000 : ℝ)*X 2 0+(1310793203/2500000000 : ℝ)*X 2 1+(-269696509/1250000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1312_s5_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((4334489309/10000000000 : ℝ)*X 0 0+(520032821/1250000000 : ℝ)*X 0 1+(141112963/312500000 : ℝ)*X 0 2+(4334489309/10000000000 : ℝ)*X 1 0+(520032821/1250000000 : ℝ)*X 1 1+(141112963/312500000 : ℝ)*X 1 2+(4334489309/10000000000 : ℝ)*X 2 0+(520032821/1250000000 : ℝ)*X 2 1+(141112963/312500000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1312_s5_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-517531359/2500000000 : ℝ)*X 0 0+(1310947339/2500000000 : ℝ)*X 0 1+(1353535367/2500000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1312_s5_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((2652791253/5000000000 : ℝ)*X 1 0+(-1986603231/10000000000 : ℝ)*X 1 1+(676767721/1250000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1312_s5_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((5305583067/10000000000 : ℝ)*X 2 0+(216565671/400000000 : ℝ)*X 2 1+(-1986602457/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1312_s5_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((2167257869/5000000000 : ℝ)*X 0 0+(2257169323/5000000000 : ℝ)*X 0 1+(1040386313/2500000000 : ℝ)*X 0 2+(2167257869/5000000000 : ℝ)*X 1 0+(2257169323/5000000000 : ℝ)*X 1 1+(1040386313/2500000000 : ℝ)*X 1 2+(2167257869/5000000000 : ℝ)*X 2 0+(2257169323/5000000000 : ℝ)*X 2 1+(1040386313/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1312_s5_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp8 : ((-33730733/10000000000 : ℝ)*X 0 0+(5582340723/10000000000 : ℝ)*X 0 1+(6214754793/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1312_s5_8 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp9 : ((249547599/2500000000 : ℝ)*X 1 0+(-2158470991/5000000000 : ℝ)*X 1 1+(1739198697/2500000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1312_s5_9 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp10 : ((249548741/2500000000 : ℝ)*X 2 0+(278272181/400000000 : ℝ)*X 2 1+(-2158463893/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1312_s5_10 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp11 : ((720525109/5000000000 : ℝ)*X 0 0+(1387136819/2500000000 : ℝ)*X 0 1+(2774864977/5000000000 : ℝ)*X 0 2+(720525109/5000000000 : ℝ)*X 1 0+(1387136819/2500000000 : ℝ)*X 1 1+(2774864977/5000000000 : ℝ)*X 1 2+(720525109/5000000000 : ℝ)*X 2 0+(1387136819/2500000000 : ℝ)*X 2 1+(2774864977/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1312_s5_11 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  simp only [pair0,Pi.add_apply]
  constructor
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (1260833518521583471699953/78125000000000000000000000000 : ℝ) := by norm_num
    linear_combination (626830561/100000000000000 : ℝ)*(lower2) + (55781683/25000000000000 : ℝ)*(lower3) + (270062339655903/6250000000000 : ℝ)*(major0) + (270062339655903/6250000000000 : ℝ)*(major1) + (270062339655903/6250000000000 : ℝ)*(major2) + (5827883898297851/100000000000000 : ℝ)*(sp0) + (291394319715903/5000000000000 : ℝ)*(sp1) + (2913943080302497/50000000000000 : ℝ)*(sp2) + (112564214753867/4000000000000 : ℝ)*(sp3) + (1288153293/100000000000000 : ℝ)*(sp6) + (436868341/100000000000000 : ℝ)*(sp7) + (887615109/25000000000000 : ℝ)*(sp8) + (1054440227/100000000000000 : ℝ)*(sp9) + (53827997/5000000000000 : ℝ)*(sp11) + (703526720568739/25000000000000 : ℝ)*(f.failure) + (364242965547393/6250000000000 : ℝ)*(f.sum) + (13722703191/12500000000000000000000000 : ℝ)*base66 + (1135435939602099/312500000000000000000000000000 : ℝ)*base68 + (13930554589914599/312500000000000000000000000000 : ℝ)*base70 + (3440998598977099/312500000000000000000000000000 : ℝ)*base72 + (7890910383/6250000000000000000000000 : ℝ)*base74 + (2898502018664599/312500000000000000000000000000 : ℝ)*base76 + (15579186650085401/312500000000000000000000000000 : ℝ)*base77 + (3308995350227099/312500000000000000000000000000 : ℝ)*base80 + (61258433307/25000000000000000000000000 : ℝ)*base82 + (1/100000000000000 : ℝ)*base84 + (1/100000000000000 : ℝ)*base86 + (1/100000000000000 : ℝ)*base88 + (26393643/2500000000000000000000 : ℝ)*base89 + (26393643/2500000000000000000000 : ℝ)*base91 + (26393643/2500000000000000000000 : ℝ)*base93 + hcertificate_margin
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (4548268769398277544008271/1062500000000000000000000000000 : ℝ) := by norm_num
    linear_combination (18152001/20000000000000 : ℝ)*(lower3) + (3776521/2000000000000 : ℝ)*(lower5) + (217617900107863/5000000000000 : ℝ)*(major0) + (217617900107863/5000000000000 : ℝ)*(major1) + (217617900107863/5000000000000 : ℝ)*(major2) + (13871936639/100000000000000 : ℝ)*(sp2) + (631720423/20000000000000 : ℝ)*(sp3) + (5870181660505121/100000000000000 : ℝ)*(sp4) + (5870184993769089/100000000000000 : ℝ)*(sp5) + (2935085107730613/50000000000000 : ℝ)*(sp6) + (1417263165096981/50000000000000 : ℝ)*(sp7) + (104164499/3125000000000 : ℝ)*(sp8) + (113296403/12500000000000 : ℝ)*(sp10) + (1379058563/100000000000000 : ℝ)*(sp11) + (35431635848183/1250000000000 : ℝ)*(f.failure) + (5870184993769089/100000000000000 : ℝ)*(f.sum) + (85687938311/21250000000000000000000000 : ℝ)*base65 + (60198407728409743/4250000000000000000000000000000 : ℝ)*base68 + (19794016929909743/4250000000000000000000000000000 : ℝ)*base70 + (42202905404159743/4250000000000000000000000000000 : ℝ)*base72 + (12873685049/5312500000000000000000000 : ℝ)*base73 + (18126117604909743/4250000000000000000000000000000 : ℝ)*base76 + (36079388586840257/4250000000000000000000000000000 : ℝ)*base77 + (35826794109909743/4250000000000000000000000000000 : ℝ)*base80 + (228690330849/85000000000000000000000000 : ℝ)*base81 + (211871/125000000000000000000 : ℝ)*base89 + (211871/125000000000000000000 : ℝ)*base91 + (211871/125000000000000000000 : ℝ)*base93 + hcertificate_margin
theorem rectangle_w1312_s5 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4271/1024 : ℝ) ≤ p) (hpb : p ≤ (267/64 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (153547737/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (7377/50000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (5507/50000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (5533/50000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (7349/50000 : ℝ)*pair X i i := by
  exact frame_interval_of_base (base_rectangle_w1312_s5 p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
theorem rectangle_block_w1312_b1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4271/1024 : ℝ) ≤ p) (hpb : p ≤ (267/64 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (153547737/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (4057/25000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (603/6250 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (5533/50000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (7349/50000 : ℝ)*pair X i i := by
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have h0 := rectangle_w1312_s3 p A d hA hpa hpb X hX hsign hratio hlower
  have h1 := rectangle_w1312_s4 p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h0 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h0 i h hih).1; nlinarith only [hh,hmain i])
  have h2 := rectangle_w1312_s5 p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h1 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h1 i h hih).1; nlinarith only [hh,hmain i])
  exact h2
end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem solution (p A d : ℝ) (hA : A ≤ 3) (hpa : (4271/1024 : ℝ) ≤ p) (hpb : p ≤ (267/64 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (153547737/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (4057/25000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (603/6250 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (5533/50000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (7349/50000 : ℝ)*pair X i i := by
  exact HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1312_b1 p A d hA hpa hpb X hX hsign hratio hlower

#print axioms solution
