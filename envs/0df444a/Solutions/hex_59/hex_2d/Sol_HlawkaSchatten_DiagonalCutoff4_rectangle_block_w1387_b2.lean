-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1387_b2
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T21:24:58.170679+00:00
-- url     : https://prove2.me/submissions/ed297f87-d4ef-439d-a1fe-53086acdff0c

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
theorem support_rectangle_w1387_s6_0 (p : ℝ) (hpa : (2173/512 : ℝ) ≤ p) (hpb : p ≤ (4347/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-2005721241/10000000000 : ℝ)*x 0 + (5410392653/10000000000 : ℝ)*x 1 + (524588263/1000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2005721241/10000000000 : ℝ)^4347 ≤ (12225357452261/100000000000000 : ℝ)^3323 := by
    have hnat : (2005721241 : ℕ)^4347*100000000000000^3323 ≤ 12225357452261^3323*10000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2005721241 10000000000 12225357452261 100000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5410392653/10000000000 : ℝ)^4347 ≤ (44773580486249/100000000000000 : ℝ)^3323 := by
    have hnat : (5410392653 : ℕ)^4347*100000000000000^3323 ≤ 44773580486249^3323*10000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5410392653 10000000000 44773580486249 100000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (524588263/1000000000 : ℝ)^4347 ≤ (43001062052757/100000000000000 : ℝ)^3323 := by
    have hnat : (524588263 : ℕ)^4347*100000000000000^3323 ≤ 43001062052757^3323*1000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      524588263 1000000000 43001062052757 100000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4347/1024 : ℝ)) 4347 3323 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-2005721241/10000000000 : ℝ), (5410392653/10000000000 : ℝ), (524588263/1000000000 : ℝ)] ![(12225357452261/100000000000000 : ℝ), (44773580486249/100000000000000 : ℝ), (43001062052757/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-2005721241/10000000000 : ℝ)|^4347 ≤ (12225357452261/100000000000000 : ℝ)^3323
        have hw : |(-2005721241/10000000000 : ℝ)|=(2005721241/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5410392653/10000000000 : ℝ)|^4347 ≤ (44773580486249/100000000000000 : ℝ)^3323
        have hw : |(5410392653/10000000000 : ℝ)|=(5410392653/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(524588263/1000000000 : ℝ)|^4347 ≤ (43001062052757/100000000000000 : ℝ)^3323
        have hw : |(524588263/1000000000 : ℝ)|=(524588263/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1387_s6_1 (p : ℝ) (hpa : (2173/512 : ℝ) ≤ p) (hpb : p ≤ (4347/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5348177449/10000000000 : ℝ)*x 0 + (-104475311/500000000 : ℝ)*x 1 + (5245882661/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5348177449/10000000000 : ℝ)^4347 ≤ (5512657438457/12500000000000 : ℝ)^3323 := by
    have hnat : (5348177449 : ℕ)^4347*12500000000000^3323 ≤ 5512657438457^3323*10000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5348177449 10000000000 5512657438457 12500000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (104475311/500000000 : ℝ)^4347 ≤ (3224419524521/25000000000000 : ℝ)^3323 := by
    have hnat : (104475311 : ℕ)^4347*25000000000000^3323 ≤ 3224419524521^3323*500000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      104475311 500000000 3224419524521 25000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5245882661/10000000000 : ℝ)^4347 ≤ (10750265596293/25000000000000 : ℝ)^3323 := by
    have hnat : (5245882661 : ℕ)^4347*25000000000000^3323 ≤ 10750265596293^3323*10000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5245882661 10000000000 10750265596293 25000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4347/1024 : ℝ)) 4347 3323 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5348177449/10000000000 : ℝ), (-104475311/500000000 : ℝ), (5245882661/10000000000 : ℝ)] ![(5512657438457/12500000000000 : ℝ), (3224419524521/25000000000000 : ℝ), (10750265596293/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5348177449/10000000000 : ℝ)|^4347 ≤ (5512657438457/12500000000000 : ℝ)^3323
        have hw : |(5348177449/10000000000 : ℝ)|=(5348177449/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-104475311/500000000 : ℝ)|^4347 ≤ (3224419524521/25000000000000 : ℝ)^3323
        have hw : |(-104475311/500000000 : ℝ)|=(104475311/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5245882661/10000000000 : ℝ)|^4347 ≤ (10750265596293/25000000000000 : ℝ)^3323
        have hw : |(5245882661/10000000000 : ℝ)|=(5245882661/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1387_s6_2 (p : ℝ) (hpa : (2173/512 : ℝ) ≤ p) (hpb : p ≤ (4347/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5348177569/10000000000 : ℝ)*x 0 + (5245882581/10000000000 : ℝ)*x 1 + (-417901233/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5348177569/10000000000 : ℝ)^4347 ≤ (11025315200527/25000000000000 : ℝ)^3323 := by
    have hnat : (5348177569 : ℕ)^4347*25000000000000^3323 ≤ 11025315200527^3323*10000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5348177569 10000000000 11025315200527 25000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5245882581/10000000000 : ℝ)^4347 ≤ (1720042461093/4000000000000 : ℝ)^3323 := by
    have hnat : (5245882581 : ℕ)^4347*4000000000000^3323 ≤ 1720042461093^3323*10000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5245882581 10000000000 1720042461093 4000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (417901233/2000000000 : ℝ)^4347 ≤ (515907106159/4000000000000 : ℝ)^3323 := by
    have hnat : (417901233 : ℕ)^4347*4000000000000^3323 ≤ 515907106159^3323*2000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      417901233 2000000000 515907106159 4000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4347/1024 : ℝ)) 4347 3323 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5348177569/10000000000 : ℝ), (5245882581/10000000000 : ℝ), (-417901233/2000000000 : ℝ)] ![(11025315200527/25000000000000 : ℝ), (1720042461093/4000000000000 : ℝ), (515907106159/4000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5348177569/10000000000 : ℝ)|^4347 ≤ (11025315200527/25000000000000 : ℝ)^3323
        have hw : |(5348177569/10000000000 : ℝ)|=(5348177569/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5245882581/10000000000 : ℝ)|^4347 ≤ (1720042461093/4000000000000 : ℝ)^3323
        have hw : |(5245882581/10000000000 : ℝ)|=(5245882581/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-417901233/2000000000 : ℝ)|^4347 ≤ (515907106159/4000000000000 : ℝ)^3323
        have hw : |(-417901233/2000000000 : ℝ)|=(417901233/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1387_s6_3 (p : ℝ) (hpa : (2173/512 : ℝ) ≤ p) (hpb : p ≤ (4347/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (431498833/1000000000 : ℝ)*x 0 + (828607279/2000000000 : ℝ)*x 1 + (4493457541/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (431498833/1000000000 : ℝ)^4347 ≤ (33304020812399/100000000000000 : ℝ)^3323 := by
    have hnat : (431498833 : ℕ)^4347*100000000000000^3323 ≤ 33304020812399^3323*1000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      431498833 1000000000 33304020812399 100000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (828607279/2000000000 : ℝ)^4347 ≤ (31578645627611/100000000000000 : ℝ)^3323 := by
    have hnat : (828607279 : ℕ)^4347*100000000000000^3323 ≤ 31578645627611^3323*2000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      828607279 2000000000 31578645627611 100000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4493457541/10000000000 : ℝ)^4347 ≤ (4389666692153/12500000000000 : ℝ)^3323 := by
    have hnat : (4493457541 : ℕ)^4347*12500000000000^3323 ≤ 4389666692153^3323*10000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4493457541 10000000000 4389666692153 12500000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4347/1024 : ℝ)) 4347 3323 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(431498833/1000000000 : ℝ), (828607279/2000000000 : ℝ), (4493457541/10000000000 : ℝ)] ![(33304020812399/100000000000000 : ℝ), (31578645627611/100000000000000 : ℝ), (4389666692153/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(431498833/1000000000 : ℝ)|^4347 ≤ (33304020812399/100000000000000 : ℝ)^3323
        have hw : |(431498833/1000000000 : ℝ)|=(431498833/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(828607279/2000000000 : ℝ)|^4347 ≤ (31578645627611/100000000000000 : ℝ)^3323
        have hw : |(828607279/2000000000 : ℝ)|=(828607279/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4493457541/10000000000 : ℝ)|^4347 ≤ (4389666692153/12500000000000 : ℝ)^3323
        have hw : |(4493457541/10000000000 : ℝ)|=(4493457541/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1387_s6_4 (p : ℝ) (hpa : (2173/512 : ℝ) ≤ p) (hpb : p ≤ (4347/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-250716611/1250000000 : ℝ)*x 0 + (2623236909/5000000000 : ℝ)*x 1 + (84528101/156250000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (250716611/1250000000 : ℝ)^4347 ≤ (489018012799/4000000000000 : ℝ)^3323 := by
    have hnat : (250716611 : ℕ)^4347*4000000000000^3323 ≤ 489018012799^3323*1250000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      250716611 1250000000 489018012799 4000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2623236909/5000000000 : ℝ)^4347 ≤ (43007401524381/100000000000000 : ℝ)^3323 := by
    have hnat : (2623236909 : ℕ)^4347*100000000000000^3323 ≤ 43007401524381^3323*5000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2623236909 5000000000 43007401524381 100000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (84528101/156250000 : ℝ)^4347 ≤ (4476714813727/10000000000000 : ℝ)^3323 := by
    have hnat : (84528101 : ℕ)^4347*10000000000000^3323 ≤ 4476714813727^3323*156250000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      84528101 156250000 4476714813727 10000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4347/1024 : ℝ)) 4347 3323 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-250716611/1250000000 : ℝ), (2623236909/5000000000 : ℝ), (84528101/156250000 : ℝ)] ![(489018012799/4000000000000 : ℝ), (43007401524381/100000000000000 : ℝ), (4476714813727/10000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-250716611/1250000000 : ℝ)|^4347 ≤ (489018012799/4000000000000 : ℝ)^3323
        have hw : |(-250716611/1250000000 : ℝ)|=(250716611/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2623236909/5000000000 : ℝ)|^4347 ≤ (43007401524381/100000000000000 : ℝ)^3323
        have hw : |(2623236909/5000000000 : ℝ)|=(2623236909/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(84528101/156250000 : ℝ)|^4347 ≤ (4476714813727/10000000000000 : ℝ)^3323
        have hw : |(84528101/156250000 : ℝ)|=(84528101/156250000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1387_s6_5 (p : ℝ) (hpa : (2173/512 : ℝ) ≤ p) (hpb : p ≤ (4347/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (2652795981/5000000000 : ℝ)*x 0 + (-1925590323/10000000000 : ℝ)*x 1 + (2704899227/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2652795981/5000000000 : ℝ)^4347 ≤ (21821225230623/50000000000000 : ℝ)^3323 := by
    have hnat : (2652795981 : ℕ)^4347*50000000000000^3323 ≤ 21821225230623^3323*5000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2652795981 5000000000 21821225230623 50000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1925590323/10000000000 : ℝ)^4347 ≤ (5795200748847/50000000000000 : ℝ)^3323 := by
    have hnat : (1925590323 : ℕ)^4347*50000000000000^3323 ≤ 5795200748847^3323*10000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1925590323 10000000000 5795200748847 50000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2704899227/5000000000 : ℝ)^4347 ≤ (22383574014509/50000000000000 : ℝ)^3323 := by
    have hnat : (2704899227 : ℕ)^4347*50000000000000^3323 ≤ 22383574014509^3323*5000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2704899227 5000000000 22383574014509 50000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4347/1024 : ℝ)) 4347 3323 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2652795981/5000000000 : ℝ), (-1925590323/10000000000 : ℝ), (2704899227/5000000000 : ℝ)] ![(21821225230623/50000000000000 : ℝ), (5795200748847/50000000000000 : ℝ), (22383574014509/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2652795981/5000000000 : ℝ)|^4347 ≤ (21821225230623/50000000000000 : ℝ)^3323
        have hw : |(2652795981/5000000000 : ℝ)|=(2652795981/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1925590323/10000000000 : ℝ)|^4347 ≤ (5795200748847/50000000000000 : ℝ)^3323
        have hw : |(-1925590323/10000000000 : ℝ)|=(1925590323/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2704899227/5000000000 : ℝ)|^4347 ≤ (22383574014509/50000000000000 : ℝ)^3323
        have hw : |(2704899227/5000000000 : ℝ)|=(2704899227/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1387_s6_6 (p : ℝ) (hpa : (2173/512 : ℝ) ≤ p) (hpb : p ≤ (4347/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (1326397993/2500000000 : ℝ)*x 0 + (1081959689/2000000000 : ℝ)*x 1 + (-962795161/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1326397993/2500000000 : ℝ)^4347 ≤ (10910612642213/25000000000000 : ℝ)^3323 := by
    have hnat : (1326397993 : ℕ)^4347*25000000000000^3323 ≤ 10910612642213^3323*2500000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1326397993 2500000000 10910612642213 25000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1081959689/2000000000 : ℝ)^4347 ≤ (4476714793159/10000000000000 : ℝ)^3323 := by
    have hnat : (1081959689 : ℕ)^4347*10000000000000^3323 ≤ 4476714793159^3323*2000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1081959689 2000000000 4476714793159 10000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (962795161/5000000000 : ℝ)^4347 ≤ (579520074491/5000000000000 : ℝ)^3323 := by
    have hnat : (962795161 : ℕ)^4347*5000000000000^3323 ≤ 579520074491^3323*5000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      962795161 5000000000 579520074491 5000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4347/1024 : ℝ)) 4347 3323 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1326397993/2500000000 : ℝ), (1081959689/2000000000 : ℝ), (-962795161/5000000000 : ℝ)] ![(10910612642213/25000000000000 : ℝ), (4476714793159/10000000000000 : ℝ), (579520074491/5000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1326397993/2500000000 : ℝ)|^4347 ≤ (10910612642213/25000000000000 : ℝ)^3323
        have hw : |(1326397993/2500000000 : ℝ)|=(1326397993/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1081959689/2000000000 : ℝ)|^4347 ≤ (4476714793159/10000000000000 : ℝ)^3323
        have hw : |(1081959689/2000000000 : ℝ)|=(1081959689/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-962795161/5000000000 : ℝ)|^4347 ≤ (579520074491/5000000000000 : ℝ)^3323
        have hw : |(-962795161/5000000000 : ℝ)|=(962795161/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1387_s6_7 (p : ℝ) (hpa : (2173/512 : ℝ) ≤ p) (hpb : p ≤ (4347/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (863002627/2000000000 : ℝ)*x 0 + (4492198331/10000000000 : ℝ)*x 1 + (1036075569/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (863002627/2000000000 : ℝ)^4347 ≤ (33304271259471/100000000000000 : ℝ)^3323 := by
    have hnat : (863002627 : ℕ)^4347*100000000000000^3323 ≤ 33304271259471^3323*2000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      863002627 2000000000 33304271259471 100000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4492198331/10000000000 : ℝ)^4347 ≤ (8776115135563/25000000000000 : ℝ)^3323 := by
    have hnat : (4492198331 : ℕ)^4347*25000000000000^3323 ≤ 8776115135563^3323*10000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4492198331 10000000000 8776115135563 25000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1036075569/2500000000 : ℝ)^4347 ≤ (31591268185619/100000000000000 : ℝ)^3323 := by
    have hnat : (1036075569 : ℕ)^4347*100000000000000^3323 ≤ 31591268185619^3323*2500000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1036075569 2500000000 31591268185619 100000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4347/1024 : ℝ)) 4347 3323 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(863002627/2000000000 : ℝ), (4492198331/10000000000 : ℝ), (1036075569/2500000000 : ℝ)] ![(33304271259471/100000000000000 : ℝ), (8776115135563/25000000000000 : ℝ), (31591268185619/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(863002627/2000000000 : ℝ)|^4347 ≤ (33304271259471/100000000000000 : ℝ)^3323
        have hw : |(863002627/2000000000 : ℝ)|=(863002627/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4492198331/10000000000 : ℝ)|^4347 ≤ (8776115135563/25000000000000 : ℝ)^3323
        have hw : |(4492198331/10000000000 : ℝ)|=(4492198331/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1036075569/2500000000 : ℝ)|^4347 ≤ (31591268185619/100000000000000 : ℝ)^3323
        have hw : |(1036075569/2500000000 : ℝ)|=(1036075569/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1387_s6 (p A d : ℝ) (hA : A ≤ 3) (hpa : (2173/512 : ℝ) ≤ p) (hpb : p ≤ (4347/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (156504483/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (737/5000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (5623/50000 : ℝ)*pair X i i ≤ pair X i h) :
    (11251/100000 : ℝ)*pair X 0 0 ≤ pair X 0 1 ∧ pair X 0 1 ≤ (7367/50000 : ℝ)*pair X 0 0 := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (737/5000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (5623/50000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (737/5000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (5623/50000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (737/5000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (5623/50000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (737/5000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (5623/50000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (737/5000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (5623/50000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (737/5000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (5623/50000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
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
  have hpowlo : (5623/50000 : ℝ) ^ (2173/512 : ℝ) ≤ (187643009736079/2000000000000000000 : ℝ) := by
    have hpowers : (5623/50000 : ℝ)^2173 ≤ (187643009736079/2000000000000000000 : ℝ)^512 := by
      have hnat : (5623 : ℕ)^2173*2000000000000000000^512 ≤ 187643009736079^512*50000^2173 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        5623 50000 187643009736079 2000000000000000000 2173 512 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (5623/50000 : ℝ)) (X := (187643009736079/2000000000000000000 : ℝ)) (by norm_num) (by norm_num) 2173 512 (by norm_num) hpowers
    exact h
  have hpowhi : (737/5000 : ℝ) ^ (2173/512 : ℝ) ≤ (14789598847372769/50000000000000000000 : ℝ) := by
    have hpowers : (737/5000 : ℝ)^2173 ≤ (14789598847372769/50000000000000000000 : ℝ)^512 := by
      have hnat : (737 : ℕ)^2173*50000000000000000000^512 ≤ 14789598847372769^512*5000^2173 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        737 5000 14789598847372769 50000000000000000000 2173 512 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (737/5000 : ℝ)) (X := (14789598847372769/50000000000000000000 : ℝ)) (by norm_num) (by norm_num) 2173 512 (by norm_num) hpowers
    exact h
  have hcorner00 : (1000187643009736079/1000000000000000000 : ℝ) ≤ (10000442090804499/10000000000000000 : ℝ) ^ (2173/512 : ℝ) := by
    have hpowers : (1000187643009736079/1000000000000000000 : ℝ)^512 ≤ (10000442090804499/10000000000000000 : ℝ)^2173 := by
      have hnat : (1000187643009736079 : ℕ)^512*10000000000000000^2173 ≤ 10000442090804499^2173*1000000000000000000^512 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        1000187643009736079 1000000000000000000 10000442090804499 10000000000000000 512 2173 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10000442090804499/10000000000000000 : ℝ)) (X := (1000187643009736079/1000000000000000000 : ℝ)) (by norm_num) 2173 512 (by norm_num) hpowers
    exact h
  have hcorner10 : (6252435084261346843/6250000000000000000 : ℝ) ≤ (2500229466642081/2500000000000000 : ℝ) ^ (2173/512 : ℝ) := by
    have hpowers : (6252435084261346843/6250000000000000000 : ℝ)^512 ≤ (2500229466642081/2500000000000000 : ℝ)^2173 := by
      have hnat : (6252435084261346843 : ℕ)^512*2500000000000000^2173 ≤ 2500229466642081^2173*6250000000000000000^512 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        6252435084261346843 6250000000000000000 2500229466642081 2500000000000000 512 2173 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2500229466642081/2500000000000000 : ℝ)) (X := (6252435084261346843/6250000000000000000 : ℝ)) (by norm_num) 2173 512 (by norm_num) hpowers
    exact h
  have hcorner11 : (25014789598847372769/25000000000000000000 : ℝ) ≤ (10001393642332149/10000000000000000 : ℝ) ^ (2173/512 : ℝ) := by
    have hpowers : (25014789598847372769/25000000000000000000 : ℝ)^512 ≤ (10001393642332149/10000000000000000 : ℝ)^2173 := by
      have hnat : (25014789598847372769 : ℕ)^512*10000000000000000^2173 ≤ 10001393642332149^2173*25000000000000000000^512 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        25014789598847372769 25000000000000000000 10001393642332149 10000000000000000 512 2173 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10001393642332149/10000000000000000 : ℝ)) (X := (25014789598847372769/25000000000000000000 : ℝ)) (by norm_num) 2173 512 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(187643009736079/2000000000000000000 : ℝ) ≤ ((17465421758395483803/17470000000000000000 : ℝ)+2*(19031030553/13976000000000 : ℝ)*(5623/50000 : ℝ))^(2173/512 : ℝ) := by
    rw [show (17465421758395483803/17470000000000000000 : ℝ)+2*(19031030553/13976000000000 : ℝ)*(5623/50000 : ℝ)=(10000442090804499/10000000000000000 : ℝ) by norm_num, show 1+2*(187643009736079/2000000000000000000 : ℝ)=(1000187643009736079/1000000000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(14789598847372769/50000000000000000000 : ℝ)+(187643009736079/2000000000000000000 : ℝ) ≤ ((17465421758395483803/17470000000000000000 : ℝ)+(19031030553/13976000000000 : ℝ)*((737/5000 : ℝ)+(5623/50000 : ℝ)))^(2173/512 : ℝ) := by
    rw [show (17465421758395483803/17470000000000000000 : ℝ)+(19031030553/13976000000000 : ℝ)*((737/5000 : ℝ)+(5623/50000 : ℝ))=(2500229466642081/2500000000000000 : ℝ) by norm_num, show 1+(14789598847372769/50000000000000000000 : ℝ)+(187643009736079/2000000000000000000 : ℝ)=(6252435084261346843/6250000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(14789598847372769/50000000000000000000 : ℝ) ≤ ((17465421758395483803/17470000000000000000 : ℝ)+2*(19031030553/13976000000000 : ℝ)*(737/5000 : ℝ))^(2173/512 : ℝ) := by
    rw [show (17465421758395483803/17470000000000000000 : ℝ)+2*(19031030553/13976000000000 : ℝ)*(737/5000 : ℝ)=(10001393642332149/10000000000000000 : ℝ) by norm_num, show 1+2*(14789598847372769/50000000000000000000 : ℝ)=(25014789598847372769/25000000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (17465421758395483803/17470000000000000000 : ℝ)*(X 1 0+X 2 0)+(19031030553/13976000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (2173/512 : ℝ)) (lo := (5623/50000 : ℝ)) (hi := (737/5000 : ℝ)) (c := (17465421758395483803/17470000000000000000 : ℝ)) (alpha := (19031030553/13976000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (17465421758395483803/17470000000000000000 : ℝ)*(X 0 1+X 2 1)+(19031030553/13976000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (2173/512 : ℝ)) (lo := (5623/50000 : ℝ)) (hi := (737/5000 : ℝ)) (c := (17465421758395483803/17470000000000000000 : ℝ)) (alpha := (19031030553/13976000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (17465421758395483803/17470000000000000000 : ℝ)*(X 0 2+X 1 2)+(19031030553/13976000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (2173/512 : ℝ)) (lo := (5623/50000 : ℝ)) (hi := (737/5000 : ℝ)) (c := (17465421758395483803/17470000000000000000 : ℝ)) (alpha := (19031030553/13976000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-2005721241/10000000000 : ℝ)*X 0 0+(5410392653/10000000000 : ℝ)*X 0 1+(524588263/1000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1387_s6_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((5348177449/10000000000 : ℝ)*X 1 0+(-104475311/500000000 : ℝ)*X 1 1+(5245882661/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1387_s6_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((5348177569/10000000000 : ℝ)*X 2 0+(5245882581/10000000000 : ℝ)*X 2 1+(-417901233/2000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1387_s6_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((431498833/1000000000 : ℝ)*X 0 0+(828607279/2000000000 : ℝ)*X 0 1+(4493457541/10000000000 : ℝ)*X 0 2+(431498833/1000000000 : ℝ)*X 1 0+(828607279/2000000000 : ℝ)*X 1 1+(4493457541/10000000000 : ℝ)*X 1 2+(431498833/1000000000 : ℝ)*X 2 0+(828607279/2000000000 : ℝ)*X 2 1+(4493457541/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1387_s6_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-250716611/1250000000 : ℝ)*X 0 0+(2623236909/5000000000 : ℝ)*X 0 1+(84528101/156250000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1387_s6_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((2652795981/5000000000 : ℝ)*X 1 0+(-1925590323/10000000000 : ℝ)*X 1 1+(2704899227/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1387_s6_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((1326397993/2500000000 : ℝ)*X 2 0+(1081959689/2000000000 : ℝ)*X 2 1+(-962795161/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1387_s6_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((863002627/2000000000 : ℝ)*X 0 0+(4492198331/10000000000 : ℝ)*X 0 1+(1036075569/2500000000 : ℝ)*X 0 2+(863002627/2000000000 : ℝ)*X 1 0+(4492198331/10000000000 : ℝ)*X 1 1+(1036075569/2500000000 : ℝ)*X 1 2+(863002627/2000000000 : ℝ)*X 2 0+(4492198331/10000000000 : ℝ)*X 2 1+(1036075569/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1387_s6_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  simp only [pair0,Pi.add_apply]
  constructor
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (4455480611640452243734548591/873500000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (6226419/625000000000 : ℝ)*(base19) + (105747007/10000000000000 : ℝ)*(base23) + (40190493/100000000000000 : ℝ)*(lower2) + (134367049/100000000000000 : ℝ)*(upper3) + (171002641/100000000000000 : ℝ)*(upper5) + (4466212817825271/100000000000000 : ℝ)*(major0) + (4466212817825271/100000000000000 : ℝ)*(major1) + (558276602228159/12500000000000 : ℝ)*(major2) + (75983440727731/1250000000000 : ℝ)*(sp0) + (1215739221652047/20000000000000 : ℝ)*(sp1) + (1215739209403441/20000000000000 : ℝ)*(sp2) + (356714817436863/12500000000000 : ℝ)*(sp3) + (5461567199/25000000000000 : ℝ)*(sp4) + (9821644293/100000000000000 : ℝ)*(sp7) + (713432090284799/25000000000000 : ℝ)*(f.failure) + (243147884179491/4000000000000 : ℝ)*(f.sum) + (4776010279441/6988000000000000000000000000 : ℝ)*base66 + (2465108432722414387/1747000000000000000000000000000000 : ℝ)*base68 + (1701559012483352427/218375000000000000000000000000000 : ℝ)*base69 + (5306625887304585613/1747000000000000000000000000000000 : ℝ)*base71 + (14566072607249/6988000000000000000000000000 : ℝ)*base74 + (3895495422048727427/218375000000000000000000000000000 : ℝ)*base75 + (1159459725996664387/1747000000000000000000000000000000 : ℝ)*base78 + (5024834624052664387/1747000000000000000000000000000000 : ℝ)*base80 + (14582301671543/3494000000000000000000000000 : ℝ)*base82 + (1/100000000000000 : ℝ)*base83 + (15253917/2500000000000000000000 : ℝ)*base89 + (15253917/2500000000000000000000 : ℝ)*base91 + (9746083/2500000000000000000000 : ℝ)*base94 + (1/100000000000000 : ℝ)*base95 + hcertificate_margin
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (174348500402563767446974701/87350000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (344692969/100000000000000 : ℝ)*(base19) + (391923351/100000000000000 : ℝ)*(base23) + (15909841/50000000000000 : ℝ)*(upper3) + (914209/5000000000000 : ℝ)*(lower4) + (10775071/20000000000000 : ℝ)*(upper5) + (449859828819263/10000000000000 : ℝ)*(major0) + (449859828819263/10000000000000 : ℝ)*(major1) + (449859828819263/10000000000000 : ℝ)*(major2) + (7337826371/100000000000000 : ℝ)*(sp1) + (936350899/12500000000000 : ℝ)*(sp2) + (306138757509151/5000000000000 : ℝ)*(sp4) + (19133648336449/312500000000 : ℝ)*(sp5) + (1530691816863119/25000000000000 : ℝ)*(sp6) + (1437210679834849/50000000000000 : ℝ)*(sp7) + (1437210679834849/50000000000000 : ℝ)*(f.failure) + (306138757509151/5000000000000 : ℝ)*(f.sum) + (1803853809423/349400000000000000000000000 : ℝ)*base66 + (1231514003150952811/174700000000000000000000000000000 : ℝ)*base68 + (3217061530041952811/174700000000000000000000000000000 : ℝ)*base70 + (2031899707104652811/174700000000000000000000000000000 : ℝ)*base72 + (2759954782809/1747000000000000000000000000 : ℝ)*base73 + (3077043440665652811/174700000000000000000000000000000 : ℝ)*base76 + (971182658425352811/174700000000000000000000000000000 : ℝ)*base78 + (808801499647352811/174700000000000000000000000000000 : ℝ)*base80 + (6294709386937/1747000000000000000000000000 : ℝ)*base82 + (1/100000000000000 : ℝ)*base88 + (68128067/5000000000000000000000 : ℝ)*base89 + (68128067/5000000000000000000000 : ℝ)*base91 + (68128067/5000000000000000000000 : ℝ)*base93 + hcertificate_margin
theorem rectangle_w1387_s6 (p A d : ℝ) (hA : A ≤ 3) (hpa : (2173/512 : ℝ) ≤ p) (hpb : p ≤ (4347/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (156504483/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (737/5000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (5623/50000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (11251/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (7367/50000 : ℝ)*pair X i i := by
  exact frame_interval_of_base (base_rectangle_w1387_s6 p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 40000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle HlawkaSchatten.DiagonalCutoff6
theorem support_rectangle_w1387_s7_0 (p : ℝ) (hpa : (2173/512 : ℝ) ≤ p) (hpb : p ≤ (4347/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-501431889/2500000000 : ℝ)*x 0 + (1082069829/2000000000 : ℝ)*x 1 + (2622960929/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (501431889/2500000000 : ℝ)^4347 ≤ (382043993909/3125000000000 : ℝ)^3323 := by
    have hnat : (501431889 : ℕ)^4347*3125000000000^3323 ≤ 382043993909^3323*2500000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      501431889 2500000000 382043993909 3125000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1082069829/2000000000 : ℝ)^4347 ≤ (44773109486233/100000000000000 : ℝ)^3323 := by
    have hnat : (1082069829 : ℕ)^4347*100000000000000^3323 ≤ 44773109486233^3323*2000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1082069829 2000000000 44773109486233 100000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2622960929/5000000000 : ℝ)^4347 ≤ (43001482698577/100000000000000 : ℝ)^3323 := by
    have hnat : (2622960929 : ℕ)^4347*100000000000000^3323 ≤ 43001482698577^3323*5000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2622960929 5000000000 43001482698577 100000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4347/1024 : ℝ)) 4347 3323 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-501431889/2500000000 : ℝ), (1082069829/2000000000 : ℝ), (2622960929/5000000000 : ℝ)] ![(382043993909/3125000000000 : ℝ), (44773109486233/100000000000000 : ℝ), (43001482698577/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-501431889/2500000000 : ℝ)|^4347 ≤ (382043993909/3125000000000 : ℝ)^3323
        have hw : |(-501431889/2500000000 : ℝ)|=(501431889/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1082069829/2000000000 : ℝ)|^4347 ≤ (44773109486233/100000000000000 : ℝ)^3323
        have hw : |(1082069829/2000000000 : ℝ)|=(1082069829/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2622960929/5000000000 : ℝ)|^4347 ≤ (43001482698577/100000000000000 : ℝ)^3323
        have hw : |(2622960929/5000000000 : ℝ)|=(2622960929/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1387_s7_1 (p : ℝ) (hpa : (2173/512 : ℝ) ≤ p) (hpb : p ≤ (4347/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (668520693/1250000000 : ℝ)*x 0 + (-2089470189/10000000000 : ℝ)*x 1 + (5245921769/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (668520693/1250000000 : ℝ)^4347 ≤ (2205056554367/5000000000000 : ℝ)^3323 := by
    have hnat : (668520693 : ℕ)^4347*5000000000000^3323 ≤ 2205056554367^3323*1250000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      668520693 1250000000 2205056554367 5000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2089470189/10000000000 : ℝ)^4347 ≤ (12897387158827/100000000000000 : ℝ)^3323 := by
    have hnat : (2089470189 : ℕ)^4347*100000000000000^3323 ≤ 12897387158827^3323*10000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2089470189 10000000000 12897387158827 100000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5245921769/10000000000 : ℝ)^4347 ≤ (2150074087211/5000000000000 : ℝ)^3323 := by
    have hnat : (5245921769 : ℕ)^4347*5000000000000^3323 ≤ 2150074087211^3323*10000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5245921769 10000000000 2150074087211 5000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4347/1024 : ℝ)) 4347 3323 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(668520693/1250000000 : ℝ), (-2089470189/10000000000 : ℝ), (5245921769/10000000000 : ℝ)] ![(2205056554367/5000000000000 : ℝ), (12897387158827/100000000000000 : ℝ), (2150074087211/5000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(668520693/1250000000 : ℝ)|^4347 ≤ (2205056554367/5000000000000 : ℝ)^3323
        have hw : |(668520693/1250000000 : ℝ)|=(668520693/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2089470189/10000000000 : ℝ)|^4347 ≤ (12897387158827/100000000000000 : ℝ)^3323
        have hw : |(-2089470189/10000000000 : ℝ)|=(2089470189/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5245921769/10000000000 : ℝ)|^4347 ≤ (2150074087211/5000000000000 : ℝ)^3323
        have hw : |(5245921769/10000000000 : ℝ)|=(5245921769/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1387_s7_2 (p : ℝ) (hpa : (2173/512 : ℝ) ≤ p) (hpb : p ≤ (4347/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5348166037/10000000000 : ℝ)*x 0 + (1311480387/2500000000 : ℝ)*x 1 + (-2089469823/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5348166037/10000000000 : ℝ)^4347 ≤ (22050568202687/50000000000000 : ℝ)^3323 := by
    have hnat : (5348166037 : ℕ)^4347*50000000000000^3323 ≤ 22050568202687^3323*10000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5348166037 10000000000 22050568202687 50000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1311480387/2500000000 : ℝ)^4347 ≤ (10750369843603/25000000000000 : ℝ)^3323 := by
    have hnat : (1311480387 : ℕ)^4347*25000000000000^3323 ≤ 10750369843603^3323*2500000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1311480387 2500000000 10750369843603 25000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2089469823/10000000000 : ℝ)^4347 ≤ (12897384203497/100000000000000 : ℝ)^3323 := by
    have hnat : (2089469823 : ℕ)^4347*100000000000000^3323 ≤ 12897384203497^3323*10000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2089469823 10000000000 12897384203497 100000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4347/1024 : ℝ)) 4347 3323 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5348166037/10000000000 : ℝ), (1311480387/2500000000 : ℝ), (-2089469823/10000000000 : ℝ)] ![(22050568202687/50000000000000 : ℝ), (10750369843603/25000000000000 : ℝ), (12897384203497/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5348166037/10000000000 : ℝ)|^4347 ≤ (22050568202687/50000000000000 : ℝ)^3323
        have hw : |(5348166037/10000000000 : ℝ)|=(5348166037/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1311480387/2500000000 : ℝ)|^4347 ≤ (10750369843603/25000000000000 : ℝ)^3323
        have hw : |(1311480387/2500000000 : ℝ)|=(1311480387/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2089469823/10000000000 : ℝ)|^4347 ≤ (12897384203497/100000000000000 : ℝ)^3323
        have hw : |(-2089469823/10000000000 : ℝ)|=(2089469823/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1387_s7_3 (p : ℝ) (hpa : (2173/512 : ℝ) ≤ p) (hpb : p ≤ (4347/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (215749547/500000000 : ℝ)*x 0 + (828624907/2000000000 : ℝ)*x 1 + (2246684501/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (215749547/500000000 : ℝ)^4347 ≤ (166520235823/500000000000 : ℝ)^3323 := by
    have hnat : (215749547 : ℕ)^4347*500000000000^3323 ≤ 166520235823^3323*500000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      215749547 500000000 166520235823 500000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (828624907/2000000000 : ℝ)^4347 ≤ (3157952446499/10000000000000 : ℝ)^3323 := by
    have hnat : (828624907 : ℕ)^4347*10000000000000^3323 ≤ 3157952446499^3323*2000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      828624907 2000000000 3157952446499 10000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2246684501/5000000000 : ℝ)^4347 ≤ (35116428360281/100000000000000 : ℝ)^3323 := by
    have hnat : (2246684501 : ℕ)^4347*100000000000000^3323 ≤ 35116428360281^3323*5000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2246684501 5000000000 35116428360281 100000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4347/1024 : ℝ)) 4347 3323 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(215749547/500000000 : ℝ), (828624907/2000000000 : ℝ), (2246684501/5000000000 : ℝ)] ![(166520235823/500000000000 : ℝ), (3157952446499/10000000000000 : ℝ), (35116428360281/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(215749547/500000000 : ℝ)|^4347 ≤ (166520235823/500000000000 : ℝ)^3323
        have hw : |(215749547/500000000 : ℝ)|=(215749547/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(828624907/2000000000 : ℝ)|^4347 ≤ (3157952446499/10000000000000 : ℝ)^3323
        have hw : |(828624907/2000000000 : ℝ)|=(828624907/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2246684501/5000000000 : ℝ)|^4347 ≤ (35116428360281/100000000000000 : ℝ)^3323
        have hw : |(2246684501/5000000000 : ℝ)|=(2246684501/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1387_s7_4 (p : ℝ) (hpa : (2173/512 : ℝ) ≤ p) (hpb : p ≤ (4347/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-2005739279/10000000000 : ℝ)*x 0 + (5246512393/10000000000 : ℝ)*x 1 + (1081951109/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2005739279/10000000000 : ℝ)^4347 ≤ (12225501278881/100000000000000 : ℝ)^3323 := by
    have hnat : (2005739279 : ℕ)^4347*100000000000000^3323 ≤ 12225501278881^3323*10000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2005739279 10000000000 12225501278881 100000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5246512393/10000000000 : ℝ)^4347 ≤ (43007815182373/100000000000000 : ℝ)^3323 := by
    have hnat : (5246512393 : ℕ)^4347*100000000000000^3323 ≤ 43007815182373^3323*10000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5246512393 10000000000 43007815182373 100000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1081951109/2000000000 : ℝ)^4347 ≤ (44766683529247/100000000000000 : ℝ)^3323 := by
    have hnat : (1081951109 : ℕ)^4347*100000000000000^3323 ≤ 44766683529247^3323*2000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1081951109 2000000000 44766683529247 100000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4347/1024 : ℝ)) 4347 3323 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-2005739279/10000000000 : ℝ), (5246512393/10000000000 : ℝ), (1081951109/2000000000 : ℝ)] ![(12225501278881/100000000000000 : ℝ), (43007815182373/100000000000000 : ℝ), (44766683529247/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-2005739279/10000000000 : ℝ)|^4347 ≤ (12225501278881/100000000000000 : ℝ)^3323
        have hw : |(-2005739279/10000000000 : ℝ)|=(2005739279/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5246512393/10000000000 : ℝ)|^4347 ≤ (43007815182373/100000000000000 : ℝ)^3323
        have hw : |(5246512393/10000000000 : ℝ)|=(5246512393/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1081951109/2000000000 : ℝ)|^4347 ≤ (44766683529247/100000000000000 : ℝ)^3323
        have hw : |(1081951109/2000000000 : ℝ)|=(1081951109/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1387_s7_5 (p : ℝ) (hpa : (2173/512 : ℝ) ≤ p) (hpb : p ≤ (4347/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (165800049/312500000 : ℝ)*x 0 + (-192563621/1000000000 : ℝ)*x 1 + (676219441/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (165800049/312500000 : ℝ)^4347 ≤ (8728510765429/20000000000000 : ℝ)^3323 := by
    have hnat : (165800049 : ℕ)^4347*20000000000000^3323 ≤ 8728510765429^3323*312500000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      165800049 312500000 8728510765429 20000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (192563621/1000000000 : ℝ)^4347 ≤ (11590762811989/100000000000000 : ℝ)^3323 := by
    have hnat : (192563621 : ℕ)^4347*100000000000000^3323 ≤ 11590762811989^3323*1000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      192563621 1000000000 11590762811989 100000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (676219441/1250000000 : ℝ)^4347 ≤ (22383341672609/50000000000000 : ℝ)^3323 := by
    have hnat : (676219441 : ℕ)^4347*50000000000000^3323 ≤ 22383341672609^3323*1250000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      676219441 1250000000 22383341672609 50000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4347/1024 : ℝ)) 4347 3323 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(165800049/312500000 : ℝ), (-192563621/1000000000 : ℝ), (676219441/1250000000 : ℝ)] ![(8728510765429/20000000000000 : ℝ), (11590762811989/100000000000000 : ℝ), (22383341672609/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(165800049/312500000 : ℝ)|^4347 ≤ (8728510765429/20000000000000 : ℝ)^3323
        have hw : |(165800049/312500000 : ℝ)|=(165800049/312500000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-192563621/1000000000 : ℝ)|^4347 ≤ (11590762811989/100000000000000 : ℝ)^3323
        have hw : |(-192563621/1000000000 : ℝ)|=(192563621/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(676219441/1250000000 : ℝ)|^4347 ≤ (22383341672609/50000000000000 : ℝ)^3323
        have hw : |(676219441/1250000000 : ℝ)|=(676219441/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1387_s7_6 (p : ℝ) (hpa : (2173/512 : ℝ) ≤ p) (hpb : p ≤ (4347/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (431501591/1000000000 : ℝ)*x 0 + (4492111077/10000000000 : ℝ)*x 1 + (2072194457/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (431501591/1000000000 : ℝ)^4347 ≤ (6660859855533/20000000000000 : ℝ)^3323 := by
    have hnat : (431501591 : ℕ)^4347*20000000000000^3323 ≤ 6660859855533^3323*1000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      431501591 1000000000 6660859855533 20000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4492111077/10000000000 : ℝ)^4347 ≤ (7020713715897/20000000000000 : ℝ)^3323 := by
    have hnat : (4492111077 : ℕ)^4347*20000000000000^3323 ≤ 7020713715897^3323*10000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4492111077 10000000000 7020713715897 20000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2072194457/5000000000 : ℝ)^4347 ≤ (15796066063973/50000000000000 : ℝ)^3323 := by
    have hnat : (2072194457 : ℕ)^4347*50000000000000^3323 ≤ 15796066063973^3323*5000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2072194457 5000000000 15796066063973 50000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4347/1024 : ℝ)) 4347 3323 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(431501591/1000000000 : ℝ), (4492111077/10000000000 : ℝ), (2072194457/5000000000 : ℝ)] ![(6660859855533/20000000000000 : ℝ), (7020713715897/20000000000000 : ℝ), (15796066063973/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(431501591/1000000000 : ℝ)|^4347 ≤ (6660859855533/20000000000000 : ℝ)^3323
        have hw : |(431501591/1000000000 : ℝ)|=(431501591/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4492111077/10000000000 : ℝ)|^4347 ≤ (7020713715897/20000000000000 : ℝ)^3323
        have hw : |(4492111077/10000000000 : ℝ)|=(4492111077/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2072194457/5000000000 : ℝ)|^4347 ≤ (15796066063973/50000000000000 : ℝ)^3323
        have hw : |(2072194457/5000000000 : ℝ)|=(2072194457/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1387_s7 (p A d : ℝ) (hA : A ≤ 3) (hpa : (2173/512 : ℝ) ≤ p) (hpb : p ≤ (4347/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (156504483/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (7367/50000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11251/100000 : ℝ)*pair X i i ≤ pair X i h) :
    (2813/25000 : ℝ)*pair X 0 0 ≤ pair X 0 1 ∧ pair X 0 1 ≤ (7367/50000 : ℝ)*pair X 0 0 := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (7367/50000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (11251/100000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (7367/50000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (11251/100000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (7367/50000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (11251/100000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (7367/50000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (11251/100000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (7367/50000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (11251/100000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (7367/50000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (11251/100000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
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
  have hpowlo : (11251/100000 : ℝ) ^ (2173/512 : ℝ) ≤ (9399866960319859/100000000000000000000 : ℝ) := by
    have hpowers : (11251/100000 : ℝ)^2173 ≤ (9399866960319859/100000000000000000000 : ℝ)^512 := by
      have hnat : (11251 : ℕ)^2173*100000000000000000000^512 ≤ 9399866960319859^512*100000^2173 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        11251 100000 9399866960319859 100000000000000000000 2173 512 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (11251/100000 : ℝ)) (X := (9399866960319859/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 2173 512 (by norm_num) hpowers
    exact h
  have hpowhi : (7367/50000 : ℝ) ^ (2173/512 : ℝ) ≤ (14764065181773179/50000000000000000000 : ℝ) := by
    have hpowers : (7367/50000 : ℝ)^2173 ≤ (14764065181773179/50000000000000000000 : ℝ)^512 := by
      have hnat : (7367 : ℕ)^2173*50000000000000000000^512 ≤ 14764065181773179^512*50000^2173 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        7367 50000 14764065181773179 50000000000000000000 2173 512 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (7367/50000 : ℝ)) (X := (14764065181773179/50000000000000000000 : ℝ)) (by norm_num) (by norm_num) 2173 512 (by norm_num) hpowers
    exact h
  have hcorner00 : (50009399866960319859/50000000000000000000 : ℝ) ≤ (10000442925552073/10000000000000000 : ℝ) ^ (2173/512 : ℝ) := by
    have hpowers : (50009399866960319859/50000000000000000000 : ℝ)^512 ≤ (10000442925552073/10000000000000000 : ℝ)^2173 := by
      have hnat : (50009399866960319859 : ℕ)^512*10000000000000000^2173 ≤ 10000442925552073^2173*50000000000000000000^512 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50009399866960319859 50000000000000000000 10000442925552073 10000000000000000 512 2173 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10000442925552073/10000000000000000 : ℝ)) (X := (50009399866960319859/50000000000000000000 : ℝ)) (by norm_num) 2173 512 (by norm_num) hpowers
    exact h
  have hcorner10 : (100038927997323866217/100000000000000000000 : ℝ) ≤ (1250114635124091/1250000000000000 : ℝ) ^ (2173/512 : ℝ) := by
    have hpowers : (100038927997323866217/100000000000000000000 : ℝ)^512 ≤ (1250114635124091/1250000000000000 : ℝ)^2173 := by
      have hnat : (100038927997323866217 : ℕ)^512*1250000000000000^2173 ≤ 1250114635124091^2173*100000000000000000000^512 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        100038927997323866217 100000000000000000000 1250114635124091 1250000000000000 512 2173 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (1250114635124091/1250000000000000 : ℝ)) (X := (100038927997323866217/100000000000000000000 : ℝ)) (by norm_num) 2173 512 (by norm_num) hpowers
    exact h
  have hcorner11 : (25014764065181773179/25000000000000000000 : ℝ) ≤ (10001391236433383/10000000000000000 : ℝ) ^ (2173/512 : ℝ) := by
    have hpowers : (25014764065181773179/25000000000000000000 : ℝ)^512 ≤ (10001391236433383/10000000000000000 : ℝ)^2173 := by
      have hnat : (25014764065181773179 : ℕ)^512*10000000000000000^2173 ≤ 10001391236433383^2173*25000000000000000000^512 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        25014764065181773179 25000000000000000000 10001391236433383 10000000000000000 512 2173 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10001391236433383/10000000000000000 : ℝ)) (X := (25014764065181773179/25000000000000000000 : ℝ)) (by norm_num) 2173 512 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(9399866960319859/100000000000000000000 : ℝ) ≤ ((34820873263972251449/34830000000000000000 : ℝ)+2*(94831088131/69660000000000 : ℝ)*(11251/100000 : ℝ))^(2173/512 : ℝ) := by
    rw [show (34820873263972251449/34830000000000000000 : ℝ)+2*(94831088131/69660000000000 : ℝ)*(11251/100000 : ℝ)=(10000442925552073/10000000000000000 : ℝ) by norm_num, show 1+2*(9399866960319859/100000000000000000000 : ℝ)=(50009399866960319859/50000000000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(14764065181773179/50000000000000000000 : ℝ)+(9399866960319859/100000000000000000000 : ℝ) ≤ ((34820873263972251449/34830000000000000000 : ℝ)+(94831088131/69660000000000 : ℝ)*((7367/50000 : ℝ)+(11251/100000 : ℝ)))^(2173/512 : ℝ) := by
    rw [show (34820873263972251449/34830000000000000000 : ℝ)+(94831088131/69660000000000 : ℝ)*((7367/50000 : ℝ)+(11251/100000 : ℝ))=(1250114635124091/1250000000000000 : ℝ) by norm_num, show 1+(14764065181773179/50000000000000000000 : ℝ)+(9399866960319859/100000000000000000000 : ℝ)=(100038927997323866217/100000000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(14764065181773179/50000000000000000000 : ℝ) ≤ ((34820873263972251449/34830000000000000000 : ℝ)+2*(94831088131/69660000000000 : ℝ)*(7367/50000 : ℝ))^(2173/512 : ℝ) := by
    rw [show (34820873263972251449/34830000000000000000 : ℝ)+2*(94831088131/69660000000000 : ℝ)*(7367/50000 : ℝ)=(10001391236433383/10000000000000000 : ℝ) by norm_num, show 1+2*(14764065181773179/50000000000000000000 : ℝ)=(25014764065181773179/25000000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (34820873263972251449/34830000000000000000 : ℝ)*(X 1 0+X 2 0)+(94831088131/69660000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (2173/512 : ℝ)) (lo := (11251/100000 : ℝ)) (hi := (7367/50000 : ℝ)) (c := (34820873263972251449/34830000000000000000 : ℝ)) (alpha := (94831088131/69660000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (34820873263972251449/34830000000000000000 : ℝ)*(X 0 1+X 2 1)+(94831088131/69660000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (2173/512 : ℝ)) (lo := (11251/100000 : ℝ)) (hi := (7367/50000 : ℝ)) (c := (34820873263972251449/34830000000000000000 : ℝ)) (alpha := (94831088131/69660000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (34820873263972251449/34830000000000000000 : ℝ)*(X 0 2+X 1 2)+(94831088131/69660000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (2173/512 : ℝ)) (lo := (11251/100000 : ℝ)) (hi := (7367/50000 : ℝ)) (c := (34820873263972251449/34830000000000000000 : ℝ)) (alpha := (94831088131/69660000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-501431889/2500000000 : ℝ)*X 0 0+(1082069829/2000000000 : ℝ)*X 0 1+(2622960929/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1387_s7_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((668520693/1250000000 : ℝ)*X 1 0+(-2089470189/10000000000 : ℝ)*X 1 1+(5245921769/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1387_s7_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((5348166037/10000000000 : ℝ)*X 2 0+(1311480387/2500000000 : ℝ)*X 2 1+(-2089469823/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1387_s7_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((215749547/500000000 : ℝ)*X 0 0+(828624907/2000000000 : ℝ)*X 0 1+(2246684501/5000000000 : ℝ)*X 0 2+(215749547/500000000 : ℝ)*X 1 0+(828624907/2000000000 : ℝ)*X 1 1+(2246684501/5000000000 : ℝ)*X 1 2+(215749547/500000000 : ℝ)*X 2 0+(828624907/2000000000 : ℝ)*X 2 1+(2246684501/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1387_s7_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-2005739279/10000000000 : ℝ)*X 0 0+(5246512393/10000000000 : ℝ)*X 0 1+(1081951109/2000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1387_s7_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((165800049/312500000 : ℝ)*X 1 0+(-192563621/1000000000 : ℝ)*X 1 1+(676219441/1250000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1387_s7_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((431501591/1000000000 : ℝ)*X 0 0+(4492111077/10000000000 : ℝ)*X 0 1+(2072194457/5000000000 : ℝ)*X 0 2+(431501591/1000000000 : ℝ)*X 1 0+(4492111077/10000000000 : ℝ)*X 1 1+(2072194457/5000000000 : ℝ)*X 1 2+(431501591/1000000000 : ℝ)*X 2 0+(4492111077/10000000000 : ℝ)*X 2 1+(2072194457/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1387_s7_6 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  simp only [pair0,Pi.add_apply]
  constructor
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (971728311753438132358749517/193500000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (49865937/50000000000000 : ℝ)*(base19) + (73557469/12500000000000 : ℝ)*(base23) + (3455811/4000000000000 : ℝ)*(lower2) + (74202573/100000000000000 : ℝ)*(upper5) + (139638728878073/3125000000000 : ℝ)*(major0) + (139638728878073/3125000000000 : ℝ)*(major1) + (4468439324098337/100000000000000 : ℝ)*(major2) + (152042915451821/2500000000000 : ℝ)*(sp0) + (608171610853641/10000000000000 : ℝ)*(sp1) + (1520431721060121/25000000000000 : ℝ)*(sp2) + (1427574427631807/50000000000000 : ℝ)*(sp3) + (2713656849/25000000000000 : ℝ)*(sp4) + (704026997/6250000000000 : ℝ)*(sp5) + (538209439/25000000000000 : ℝ)*(sp6) + (285515100810137/10000000000000 : ℝ)*(f.failure) + (1520431868175059/25000000000000 : ℝ)*(f.sum) + (3318239952397/774000000000000000000000000 : ℝ)*base66 + (14747708572214851/2267578125000000000000000000000 : ℝ)*base68 + (8424442178186246771/1161000000000000000000000000000000 : ℝ)*base69 + (29180042989843721/9070312500000000000000000000000 : ℝ)*base71 + (3441182651101/774000000000000000000000000 : ℝ)*base74 + (21836439094820246771/1161000000000000000000000000000000 : ℝ)*base75 + (1575383114616297223/108843750000000000000000000000000 : ℝ)*base78 + (1871443002353734723/108843750000000000000000000000000 : ℝ)*base80 + (592315682503/435375000000000000000000000 : ℝ)*base82 + (12344171/1000000000000000000000 : ℝ)*base89 + (12344171/1000000000000000000000 : ℝ)*base91 + (2344171/1000000000000000000000 : ℝ)*base93 + hcertificate_margin
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (0 : ℝ) := by norm_num
    linear_combination (1 : ℝ)*(upper0) + hcertificate_margin
theorem rectangle_w1387_s7 (p A d : ℝ) (hA : A ≤ 3) (hpa : (2173/512 : ℝ) ≤ p) (hpb : p ≤ (4347/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (156504483/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (7367/50000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11251/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (2813/25000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (7367/50000 : ℝ)*pair X i i := by
  exact frame_interval_of_base (base_rectangle_w1387_s7 p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 40000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle HlawkaSchatten.DiagonalCutoff6
theorem support_rectangle_w1387_box_0 (p : ℝ) (hpa : (2173/512 : ℝ) ≤ p) (hpb : p ≤ (4347/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-1841958263/10000000000 : ℝ)*x 0 + (1347011807/2500000000 : ℝ)*x 1 + (1077609443/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1841958263/10000000000 : ℝ)^4347 ≤ (5468168328231/50000000000000 : ℝ)^3323 := by
    have hnat : (1841958263 : ℕ)^4347*50000000000000^3323 ≤ 5468168328231^3323*10000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1841958263 10000000000 5468168328231 50000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1347011807/2500000000 : ℝ)^4347 ≤ (22265915866819/50000000000000 : ℝ)^3323 := by
    have hnat : (1347011807 : ℕ)^4347*50000000000000^3323 ≤ 22265915866819^3323*2500000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1347011807 2500000000 22265915866819 50000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1077609443/2000000000 : ℝ)^4347 ≤ (11132957898271/25000000000000 : ℝ)^3323 := by
    have hnat : (1077609443 : ℕ)^4347*25000000000000^3323 ≤ 11132957898271^3323*2000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1077609443 2000000000 11132957898271 25000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4347/1024 : ℝ)) 4347 3323 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1841958263/10000000000 : ℝ), (1347011807/2500000000 : ℝ), (1077609443/2000000000 : ℝ)] ![(5468168328231/50000000000000 : ℝ), (22265915866819/50000000000000 : ℝ), (11132957898271/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1841958263/10000000000 : ℝ)|^4347 ≤ (5468168328231/50000000000000 : ℝ)^3323
        have hw : |(-1841958263/10000000000 : ℝ)|=(1841958263/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1347011807/2500000000 : ℝ)|^4347 ≤ (22265915866819/50000000000000 : ℝ)^3323
        have hw : |(1347011807/2500000000 : ℝ)|=(1347011807/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1077609443/2000000000 : ℝ)|^4347 ≤ (11132957898271/25000000000000 : ℝ)^3323
        have hw : |(1077609443/2000000000 : ℝ)|=(1077609443/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1387_box_1 (p : ℝ) (hpa : (2173/512 : ℝ) ≤ p) (hpb : p ≤ (4347/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (2642851151/5000000000 : ℝ)*x 0 + (-1982384677/10000000000 : ℝ)*x 1 + (215521891/400000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2642851151/5000000000 : ℝ)^4347 ≤ (339285550429/781250000000 : ℝ)^3323 := by
    have hnat : (2642851151 : ℕ)^4347*781250000000^3323 ≤ 339285550429^3323*5000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2642851151 5000000000 339285550429 781250000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1982384677/10000000000 : ℝ)^4347 ≤ (481584691183/4000000000000 : ℝ)^3323 := by
    have hnat : (1982384677 : ℕ)^4347*4000000000000^3323 ≤ 481584691183^3323*10000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1982384677 10000000000 481584691183 4000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (215521891/400000000 : ℝ)^4347 ≤ (44531832241793/100000000000000 : ℝ)^3323 := by
    have hnat : (215521891 : ℕ)^4347*100000000000000^3323 ≤ 44531832241793^3323*400000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      215521891 400000000 44531832241793 100000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4347/1024 : ℝ)) 4347 3323 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2642851151/5000000000 : ℝ), (-1982384677/10000000000 : ℝ), (215521891/400000000 : ℝ)] ![(339285550429/781250000000 : ℝ), (481584691183/4000000000000 : ℝ), (44531832241793/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2642851151/5000000000 : ℝ)|^4347 ≤ (339285550429/781250000000 : ℝ)^3323
        have hw : |(2642851151/5000000000 : ℝ)|=(2642851151/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1982384677/10000000000 : ℝ)|^4347 ≤ (481584691183/4000000000000 : ℝ)^3323
        have hw : |(-1982384677/10000000000 : ℝ)|=(1982384677/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(215521891/400000000 : ℝ)|^4347 ≤ (44531832241793/100000000000000 : ℝ)^3323
        have hw : |(215521891/400000000 : ℝ)|=(215521891/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1387_box_2 (p : ℝ) (hpa : (2173/512 : ℝ) ≤ p) (hpb : p ≤ (4347/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5285702463/10000000000 : ℝ)*x 0 + (5388047139/10000000000 : ℝ)*x 1 + (-991192323/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5285702463/10000000000 : ℝ)^4347 ≤ (43428552185357/100000000000000 : ℝ)^3323 := by
    have hnat : (5285702463 : ℕ)^4347*100000000000000^3323 ≤ 43428552185357^3323*10000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5285702463 10000000000 43428552185357 100000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5388047139/10000000000 : ℝ)^4347 ≤ (22265915385693/50000000000000 : ℝ)^3323 := by
    have hnat : (5388047139 : ℕ)^4347*50000000000000^3323 ≤ 22265915385693^3323*10000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5388047139 10000000000 22265915385693 50000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (991192323/5000000000 : ℝ)^4347 ≤ (6019808516643/50000000000000 : ℝ)^3323 := by
    have hnat : (991192323 : ℕ)^4347*50000000000000^3323 ≤ 6019808516643^3323*5000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      991192323 5000000000 6019808516643 50000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4347/1024 : ℝ)) 4347 3323 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5285702463/10000000000 : ℝ), (5388047139/10000000000 : ℝ), (-991192323/5000000000 : ℝ)] ![(43428552185357/100000000000000 : ℝ), (22265915385693/50000000000000 : ℝ), (6019808516643/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5285702463/10000000000 : ℝ)|^4347 ≤ (43428552185357/100000000000000 : ℝ)^3323
        have hw : |(5285702463/10000000000 : ℝ)|=(5285702463/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5388047139/10000000000 : ℝ)|^4347 ≤ (22265915385693/50000000000000 : ℝ)^3323
        have hw : |(5388047139/10000000000 : ℝ)|=(5388047139/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-991192323/5000000000 : ℝ)|^4347 ≤ (6019808516643/50000000000000 : ℝ)^3323
        have hw : |(-991192323/5000000000 : ℝ)|=(991192323/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1387_box_3 (p : ℝ) (hpa : (2173/512 : ℝ) ≤ p) (hpb : p ≤ (4347/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (89243281/200000000 : ℝ)*x 0 + (2122598551/5000000000 : ℝ)*x 1 + (530649603/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (89243281/200000000 : ℝ)^4347 ≤ (17398873973409/50000000000000 : ℝ)^3323 := by
    have hnat : (89243281 : ℕ)^4347*50000000000000^3323 ≤ 17398873973409^3323*200000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      89243281 200000000 17398873973409 50000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2122598551/5000000000 : ℝ)^4347 ≤ (2037570463509/6250000000000 : ℝ)^3323 := by
    have hnat : (2122598551 : ℕ)^4347*6250000000000^3323 ≤ 2037570463509^3323*5000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2122598551 5000000000 2037570463509 6250000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (530649603/1250000000 : ℝ)^4347 ≤ (652022492467/2000000000000 : ℝ)^3323 := by
    have hnat : (530649603 : ℕ)^4347*2000000000000^3323 ≤ 652022492467^3323*1250000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      530649603 1250000000 652022492467 2000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4347/1024 : ℝ)) 4347 3323 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(89243281/200000000 : ℝ), (2122598551/5000000000 : ℝ), (530649603/1250000000 : ℝ)] ![(17398873973409/50000000000000 : ℝ), (2037570463509/6250000000000 : ℝ), (652022492467/2000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(89243281/200000000 : ℝ)|^4347 ≤ (17398873973409/50000000000000 : ℝ)^3323
        have hw : |(89243281/200000000 : ℝ)|=(89243281/200000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2122598551/5000000000 : ℝ)|^4347 ≤ (2037570463509/6250000000000 : ℝ)^3323
        have hw : |(2122598551/5000000000 : ℝ)|=(2122598551/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(530649603/1250000000 : ℝ)|^4347 ≤ (652022492467/2000000000000 : ℝ)^3323
        have hw : |(530649603/1250000000 : ℝ)|=(530649603/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1387_box_4 (p : ℝ) (hpa : (2173/512 : ℝ) ≤ p) (hpb : p ≤ (4347/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-1086117081/5000000000 : ℝ)*x 0 + (2632917913/5000000000 : ℝ)*x 1 + (1053166877/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1086117081/5000000000 : ℝ)^4347 ≤ (13569720995721/100000000000000 : ℝ)^3323 := by
    have hnat : (1086117081 : ℕ)^4347*100000000000000^3323 ≤ 13569720995721^3323*5000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1086117081 5000000000 13569720995721 100000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2632917913/5000000000 : ℝ)^4347 ≤ (10803786807687/25000000000000 : ℝ)^3323 := by
    have hnat : (2632917913 : ℕ)^4347*25000000000000^3323 ≤ 10803786807687^3323*5000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2632917913 5000000000 10803786807687 25000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1053166877/2000000000 : ℝ)^4347 ≤ (4321513176069/10000000000000 : ℝ)^3323 := by
    have hnat : (1053166877 : ℕ)^4347*10000000000000^3323 ≤ 4321513176069^3323*2000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1053166877 2000000000 4321513176069 10000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4347/1024 : ℝ)) 4347 3323 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1086117081/5000000000 : ℝ), (2632917913/5000000000 : ℝ), (1053166877/2000000000 : ℝ)] ![(13569720995721/100000000000000 : ℝ), (10803786807687/25000000000000 : ℝ), (4321513176069/10000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1086117081/5000000000 : ℝ)|^4347 ≤ (13569720995721/100000000000000 : ℝ)^3323
        have hw : |(-1086117081/5000000000 : ℝ)|=(1086117081/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2632917913/5000000000 : ℝ)|^4347 ≤ (10803786807687/25000000000000 : ℝ)^3323
        have hw : |(2632917913/5000000000 : ℝ)|=(2632917913/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1053166877/2000000000 : ℝ)|^4347 ≤ (4321513176069/10000000000000 : ℝ)^3323
        have hw : |(1053166877/2000000000 : ℝ)|=(1053166877/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1387_box_5 (p : ℝ) (hpa : (2173/512 : ℝ) ≤ p) (hpb : p ≤ (4347/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5371379941/10000000000 : ℝ)*x 0 + (-2031729427/10000000000 : ℝ)*x 1 + (5265835007/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5371379941/10000000000 : ℝ)^4347 ≤ (11087928529717/25000000000000 : ℝ)^3323 := by
    have hnat : (5371379941 : ℕ)^4347*25000000000000^3323 ≤ 11087928529717^3323*10000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5371379941 10000000000 11087928529717 25000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2031729427/10000000000 : ℝ)^4347 ≤ (12433147431759/100000000000000 : ℝ)^3323 := by
    have hnat : (2031729427 : ℕ)^4347*100000000000000^3323 ≤ 12433147431759^3323*10000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2031729427 10000000000 12433147431759 100000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5265835007/10000000000 : ℝ)^4347 ≤ (21607569219129/50000000000000 : ℝ)^3323 := by
    have hnat : (5265835007 : ℕ)^4347*50000000000000^3323 ≤ 21607569219129^3323*10000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5265835007 10000000000 21607569219129 50000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4347/1024 : ℝ)) 4347 3323 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5371379941/10000000000 : ℝ), (-2031729427/10000000000 : ℝ), (5265835007/10000000000 : ℝ)] ![(11087928529717/25000000000000 : ℝ), (12433147431759/100000000000000 : ℝ), (21607569219129/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5371379941/10000000000 : ℝ)|^4347 ≤ (11087928529717/25000000000000 : ℝ)^3323
        have hw : |(5371379941/10000000000 : ℝ)|=(5371379941/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2031729427/10000000000 : ℝ)|^4347 ≤ (12433147431759/100000000000000 : ℝ)^3323
        have hw : |(-2031729427/10000000000 : ℝ)|=(2031729427/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5265835007/10000000000 : ℝ)|^4347 ≤ (21607569219129/50000000000000 : ℝ)^3323
        have hw : |(5265835007/10000000000 : ℝ)|=(5265835007/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1387_box_6 (p : ℝ) (hpa : (2173/512 : ℝ) ≤ p) (hpb : p ≤ (4347/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5371379841/10000000000 : ℝ)*x 0 + (526583477/1000000000 : ℝ)*x 1 + (-2031729879/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5371379841/10000000000 : ℝ)^4347 ≤ (22175856519359/50000000000000 : ℝ)^3323 := by
    have hnat : (5371379841 : ℕ)^4347*50000000000000^3323 ≤ 22175856519359^3323*10000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5371379841 10000000000 22175856519359 50000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (526583477/1000000000 : ℝ)^4347 ≤ (43215135893911/100000000000000 : ℝ)^3323 := by
    have hnat : (526583477 : ℕ)^4347*100000000000000^3323 ≤ 43215135893911^3323*1000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      526583477 1000000000 43215135893911 100000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2031729879/10000000000 : ℝ)^4347 ≤ (12433151050129/100000000000000 : ℝ)^3323 := by
    have hnat : (2031729879 : ℕ)^4347*100000000000000^3323 ≤ 12433151050129^3323*10000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2031729879 10000000000 12433151050129 100000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4347/1024 : ℝ)) 4347 3323 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5371379841/10000000000 : ℝ), (526583477/1000000000 : ℝ), (-2031729879/10000000000 : ℝ)] ![(22175856519359/50000000000000 : ℝ), (43215135893911/100000000000000 : ℝ), (12433151050129/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5371379841/10000000000 : ℝ)|^4347 ≤ (22175856519359/50000000000000 : ℝ)^3323
        have hw : |(5371379841/10000000000 : ℝ)|=(5371379841/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(526583477/1000000000 : ℝ)|^4347 ≤ (43215135893911/100000000000000 : ℝ)^3323
        have hw : |(526583477/1000000000 : ℝ)|=(526583477/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2031729879/10000000000 : ℝ)|^4347 ≤ (12433151050129/100000000000000 : ℝ)^3323
        have hw : |(-2031729879/10000000000 : ℝ)|=(2031729879/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1387_box_7 (p : ℝ) (hpa : (2173/512 : ℝ) ≤ p) (hpb : p ≤ (4347/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (4166826711/10000000000 : ℝ)*x 0 + (1098203441/2500000000 : ℝ)*x 1 + (2196406603/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4166826711/10000000000 : ℝ)^4347 ≤ (15908032957489/50000000000000 : ℝ)^3323 := by
    have hnat : (4166826711 : ℕ)^4347*50000000000000^3323 ≤ 15908032957489^3323*10000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4166826711 10000000000 15908032957489 50000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1098203441/2500000000 : ℝ)^4347 ≤ (17045984931713/50000000000000 : ℝ)^3323 := by
    have hnat : (1098203441 : ℕ)^4347*50000000000000^3323 ≤ 17045984931713^3323*2500000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1098203441 2500000000 17045984931713 50000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2196406603/5000000000 : ℝ)^4347 ≤ (8522991049597/25000000000000 : ℝ)^3323 := by
    have hnat : (2196406603 : ℕ)^4347*25000000000000^3323 ≤ 8522991049597^3323*5000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2196406603 5000000000 8522991049597 25000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4347/1024 : ℝ)) 4347 3323 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4166826711/10000000000 : ℝ), (1098203441/2500000000 : ℝ), (2196406603/5000000000 : ℝ)] ![(15908032957489/50000000000000 : ℝ), (17045984931713/50000000000000 : ℝ), (8522991049597/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4166826711/10000000000 : ℝ)|^4347 ≤ (15908032957489/50000000000000 : ℝ)^3323
        have hw : |(4166826711/10000000000 : ℝ)|=(4166826711/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1098203441/2500000000 : ℝ)|^4347 ≤ (17045984931713/50000000000000 : ℝ)^3323
        have hw : |(1098203441/2500000000 : ℝ)|=(1098203441/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2196406603/5000000000 : ℝ)|^4347 ≤ (8522991049597/25000000000000 : ℝ)^3323
        have hw : |(2196406603/5000000000 : ℝ)|=(2196406603/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1387_box_8 (p : ℝ) (hpa : (2173/512 : ℝ) ≤ p) (hpb : p ≤ (4347/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-2102765201/10000000000 : ℝ)*x 0 + (259074663/500000000 : ℝ)*x 1 + (1350511313/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2102765201/10000000000 : ℝ)^4347 ≤ (812802818981/6250000000000 : ℝ)^3323 := by
    have hnat : (2102765201 : ℕ)^4347*6250000000000^3323 ≤ 812802818981^3323*10000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2102765201 10000000000 812802818981 6250000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (259074663/500000000 : ℝ)^4347 ≤ (8462383719941/20000000000000 : ℝ)^3323 := by
    have hnat : (259074663 : ℕ)^4347*20000000000000^3323 ≤ 8462383719941^3323*500000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      259074663 500000000 8462383719941 20000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1350511313/2500000000 : ℝ)^4347 ≤ (44683236275473/100000000000000 : ℝ)^3323 := by
    have hnat : (1350511313 : ℕ)^4347*100000000000000^3323 ≤ 44683236275473^3323*2500000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1350511313 2500000000 44683236275473 100000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4347/1024 : ℝ)) 4347 3323 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-2102765201/10000000000 : ℝ), (259074663/500000000 : ℝ), (1350511313/2500000000 : ℝ)] ![(812802818981/6250000000000 : ℝ), (8462383719941/20000000000000 : ℝ), (44683236275473/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-2102765201/10000000000 : ℝ)|^4347 ≤ (812802818981/6250000000000 : ℝ)^3323
        have hw : |(-2102765201/10000000000 : ℝ)|=(2102765201/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(259074663/500000000 : ℝ)|^4347 ≤ (8462383719941/20000000000000 : ℝ)^3323
        have hw : |(259074663/500000000 : ℝ)|=(259074663/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1350511313/2500000000 : ℝ)|^4347 ≤ (44683236275473/100000000000000 : ℝ)^3323
        have hw : |(1350511313/2500000000 : ℝ)|=(1350511313/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1387_box_9 (p : ℝ) (hpa : (2173/512 : ℝ) ≤ p) (hpb : p ≤ (4347/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (527588449/1000000000 : ℝ)*x 0 + (-49415087/250000000 : ℝ)*x 1 + (5402045119/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (527588449/1000000000 : ℝ)^4347 ≤ (676922777891/1562500000000 : ℝ)^3323 := by
    have hnat : (527588449 : ℕ)^4347*1562500000000^3323 ≤ 676922777891^3323*1000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      527588449 1000000000 676922777891 1562500000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (49415087/250000000 : ℝ)^4347 ≤ (5996853681777/50000000000000 : ℝ)^3323 := by
    have hnat : (49415087 : ℕ)^4347*50000000000000^3323 ≤ 5996853681777^3323*250000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      49415087 250000000 5996853681777 50000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5402045119/10000000000 : ℝ)^4347 ≤ (349087772159/781250000000 : ℝ)^3323 := by
    have hnat : (5402045119 : ℕ)^4347*781250000000^3323 ≤ 349087772159^3323*10000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5402045119 10000000000 349087772159 781250000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4347/1024 : ℝ)) 4347 3323 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(527588449/1000000000 : ℝ), (-49415087/250000000 : ℝ), (5402045119/10000000000 : ℝ)] ![(676922777891/1562500000000 : ℝ), (5996853681777/50000000000000 : ℝ), (349087772159/781250000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(527588449/1000000000 : ℝ)|^4347 ≤ (676922777891/1562500000000 : ℝ)^3323
        have hw : |(527588449/1000000000 : ℝ)|=(527588449/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-49415087/250000000 : ℝ)|^4347 ≤ (5996853681777/50000000000000 : ℝ)^3323
        have hw : |(-49415087/250000000 : ℝ)|=(49415087/250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5402045119/10000000000 : ℝ)|^4347 ≤ (349087772159/781250000000 : ℝ)^3323
        have hw : |(5402045119/10000000000 : ℝ)|=(5402045119/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1387_box_10 (p : ℝ) (hpa : (2173/512 : ℝ) ≤ p) (hpb : p ≤ (4347/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5275883843/10000000000 : ℝ)*x 0 + (5402045727/10000000000 : ℝ)*x 1 + (-988301763/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5275883843/10000000000 : ℝ)^4347 ≤ (21661525417491/50000000000000 : ℝ)^3323 := by
    have hnat : (5275883843 : ℕ)^4347*50000000000000^3323 ≤ 21661525417491^3323*10000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5275883843 10000000000 21661525417491 50000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5402045727/10000000000 : ℝ)^4347 ≤ (44683241415191/100000000000000 : ℝ)^3323 := by
    have hnat : (5402045727 : ℕ)^4347*100000000000000^3323 ≤ 44683241415191^3323*10000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5402045727 10000000000 44683241415191 100000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (988301763/5000000000 : ℝ)^4347 ≤ (11993707728687/100000000000000 : ℝ)^3323 := by
    have hnat : (988301763 : ℕ)^4347*100000000000000^3323 ≤ 11993707728687^3323*5000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      988301763 5000000000 11993707728687 100000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4347/1024 : ℝ)) 4347 3323 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5275883843/10000000000 : ℝ), (5402045727/10000000000 : ℝ), (-988301763/5000000000 : ℝ)] ![(21661525417491/50000000000000 : ℝ), (44683241415191/100000000000000 : ℝ), (11993707728687/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5275883843/10000000000 : ℝ)|^4347 ≤ (21661525417491/50000000000000 : ℝ)^3323
        have hw : |(5275883843/10000000000 : ℝ)|=(5275883843/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5402045727/10000000000 : ℝ)|^4347 ≤ (44683241415191/100000000000000 : ℝ)^3323
        have hw : |(5402045727/10000000000 : ℝ)|=(5402045727/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-988301763/5000000000 : ℝ)|^4347 ≤ (11993707728687/100000000000000 : ℝ)^3323
        have hw : |(-988301763/5000000000 : ℝ)|=(988301763/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1387_box_11 (p : ℝ) (hpa : (2173/512 : ℝ) ≤ p) (hpb : p ≤ (4347/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (4495434249/10000000000 : ℝ)*x 0 + (2114137137/5000000000 : ℝ)*x 1 + (4228274919/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4495434249/10000000000 : ℝ)^4347 ≤ (35137543808429/100000000000000 : ℝ)^3323 := by
    have hnat : (4495434249 : ℕ)^4347*100000000000000^3323 ≤ 35137543808429^3323*10000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4495434249 10000000000 35137543808429 100000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2114137137/5000000000 : ℝ)^4347 ≤ (6486244971047/20000000000000 : ℝ)^3323 := by
    have hnat : (2114137137 : ℕ)^4347*20000000000000^3323 ≤ 6486244971047^3323*5000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2114137137 5000000000 6486244971047 20000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4228274919/10000000000 : ℝ)^4347 ≤ (32431231326947/100000000000000 : ℝ)^3323 := by
    have hnat : (4228274919 : ℕ)^4347*100000000000000^3323 ≤ 32431231326947^3323*10000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4228274919 10000000000 32431231326947 100000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4347/1024 : ℝ)) 4347 3323 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4495434249/10000000000 : ℝ), (2114137137/5000000000 : ℝ), (4228274919/10000000000 : ℝ)] ![(35137543808429/100000000000000 : ℝ), (6486244971047/20000000000000 : ℝ), (32431231326947/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4495434249/10000000000 : ℝ)|^4347 ≤ (35137543808429/100000000000000 : ℝ)^3323
        have hw : |(4495434249/10000000000 : ℝ)|=(4495434249/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2114137137/5000000000 : ℝ)|^4347 ≤ (6486244971047/20000000000000 : ℝ)^3323
        have hw : |(2114137137/5000000000 : ℝ)|=(2114137137/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4228274919/10000000000 : ℝ)|^4347 ≤ (32431231326947/100000000000000 : ℝ)^3323
        have hw : |(4228274919/10000000000 : ℝ)|=(4228274919/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1387_box_12 (p : ℝ) (hpa : (2173/512 : ℝ) ≤ p) (hpb : p ≤ (4347/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-1911680587/10000000000 : ℝ)*x 0 + (2735140433/5000000000 : ℝ)*x 1 + (5254733137/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1911680587/10000000000 : ℝ)^4347 ≤ (5740499362983/50000000000000 : ℝ)^3323 := by
    have hnat : (1911680587 : ℕ)^4347*50000000000000^3323 ≤ 5740499362983^3323*10000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1911680587 10000000000 5740499362983 50000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2735140433/5000000000 : ℝ)^4347 ≤ (9084601956101/20000000000000 : ℝ)^3323 := by
    have hnat : (2735140433 : ℕ)^4347*20000000000000^3323 ≤ 9084601956101^3323*5000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2735140433 5000000000 9084601956101 20000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5254733137/10000000000 : ℝ)^4347 ≤ (43095991488057/100000000000000 : ℝ)^3323 := by
    have hnat : (5254733137 : ℕ)^4347*100000000000000^3323 ≤ 43095991488057^3323*10000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5254733137 10000000000 43095991488057 100000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4347/1024 : ℝ)) 4347 3323 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1911680587/10000000000 : ℝ), (2735140433/5000000000 : ℝ), (5254733137/10000000000 : ℝ)] ![(5740499362983/50000000000000 : ℝ), (9084601956101/20000000000000 : ℝ), (43095991488057/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1911680587/10000000000 : ℝ)|^4347 ≤ (5740499362983/50000000000000 : ℝ)^3323
        have hw : |(-1911680587/10000000000 : ℝ)|=(1911680587/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2735140433/5000000000 : ℝ)|^4347 ≤ (9084601956101/20000000000000 : ℝ)^3323
        have hw : |(2735140433/5000000000 : ℝ)|=(2735140433/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5254733137/10000000000 : ℝ)|^4347 ≤ (43095991488057/100000000000000 : ℝ)^3323
        have hw : |(5254733137/10000000000 : ℝ)|=(5254733137/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1387_box_13 (p : ℝ) (hpa : (2173/512 : ℝ) ≤ p) (hpb : p ≤ (4347/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5379161663/10000000000 : ℝ)*x 0 + (-1018054929/5000000000 : ℝ)*x 1 + (1050946551/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5379161663/10000000000 : ℝ)^4347 ≤ (22217893549883/50000000000000 : ℝ)^3323 := by
    have hnat : (5379161663 : ℕ)^4347*50000000000000^3323 ≤ 22217893549883^3323*10000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5379161663 10000000000 22217893549883 50000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1018054929/5000000000 : ℝ)^4347 ≤ (12468225488753/100000000000000 : ℝ)^3323 := by
    have hnat : (1018054929 : ℕ)^4347*100000000000000^3323 ≤ 12468225488753^3323*5000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1018054929 5000000000 12468225488753 100000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1050946551/2000000000 : ℝ)^4347 ≤ (43095987389709/100000000000000 : ℝ)^3323 := by
    have hnat : (1050946551 : ℕ)^4347*100000000000000^3323 ≤ 43095987389709^3323*2000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1050946551 2000000000 43095987389709 100000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4347/1024 : ℝ)) 4347 3323 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5379161663/10000000000 : ℝ), (-1018054929/5000000000 : ℝ), (1050946551/2000000000 : ℝ)] ![(22217893549883/50000000000000 : ℝ), (12468225488753/100000000000000 : ℝ), (43095987389709/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5379161663/10000000000 : ℝ)|^4347 ≤ (22217893549883/50000000000000 : ℝ)^3323
        have hw : |(5379161663/10000000000 : ℝ)|=(5379161663/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1018054929/5000000000 : ℝ)|^4347 ≤ (12468225488753/100000000000000 : ℝ)^3323
        have hw : |(-1018054929/5000000000 : ℝ)|=(1018054929/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1050946551/2000000000 : ℝ)|^4347 ≤ (43095987389709/100000000000000 : ℝ)^3323
        have hw : |(1050946551/2000000000 : ℝ)|=(1050946551/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1387_box_14 (p : ℝ) (hpa : (2173/512 : ℝ) ≤ p) (hpb : p ≤ (4347/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (215166483/400000000 : ℝ)*x 0 + (2627366139/5000000000 : ℝ)*x 1 + (-2036109943/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (215166483/400000000 : ℝ)^4347 ≤ (44435791551967/100000000000000 : ℝ)^3323 := by
    have hnat : (215166483 : ℕ)^4347*100000000000000^3323 ≤ 44435791551967^3323*400000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      215166483 400000000 44435791551967 100000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2627366139/5000000000 : ℝ)^4347 ≤ (21547991136069/50000000000000 : ℝ)^3323 := by
    have hnat : (2627366139 : ℕ)^4347*50000000000000^3323 ≤ 21547991136069^3323*5000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2627366139 5000000000 21547991136069 50000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2036109943/10000000000 : ℝ)^4347 ≤ (12468226169651/100000000000000 : ℝ)^3323 := by
    have hnat : (2036109943 : ℕ)^4347*100000000000000^3323 ≤ 12468226169651^3323*10000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2036109943 10000000000 12468226169651 100000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4347/1024 : ℝ)) 4347 3323 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(215166483/400000000 : ℝ), (2627366139/5000000000 : ℝ), (-2036109943/10000000000 : ℝ)] ![(44435791551967/100000000000000 : ℝ), (21547991136069/50000000000000 : ℝ), (12468226169651/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(215166483/400000000 : ℝ)|^4347 ≤ (44435791551967/100000000000000 : ℝ)^3323
        have hw : |(215166483/400000000 : ℝ)|=(215166483/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2627366139/5000000000 : ℝ)|^4347 ≤ (21547991136069/50000000000000 : ℝ)^3323
        have hw : |(2627366139/5000000000 : ℝ)|=(2627366139/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2036109943/10000000000 : ℝ)|^4347 ≤ (12468226169651/100000000000000 : ℝ)^3323
        have hw : |(-2036109943/10000000000 : ℝ)|=(2036109943/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1387_box_15 (p : ℝ) (hpa : (2173/512 : ℝ) ≤ p) (hpb : p ≤ (4347/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (4139548609/10000000000 : ℝ)*x 0 + (550776517/1250000000 : ℝ)*x 1 + (2203106437/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4139548609/10000000000 : ℝ)^4347 ≤ (15771936899367/50000000000000 : ℝ)^3323 := by
    have hnat : (4139548609 : ℕ)^4347*50000000000000^3323 ≤ 15771936899367^3323*10000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4139548609 10000000000 15771936899367 50000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (550776517/1250000000 : ℝ)^4347 ≤ (17114029669271/50000000000000 : ℝ)^3323 := by
    have hnat : (550776517 : ℕ)^4347*50000000000000^3323 ≤ 17114029669271^3323*1250000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      550776517 1250000000 17114029669271 50000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2203106437/5000000000 : ℝ)^4347 ≤ (17114033419023/50000000000000 : ℝ)^3323 := by
    have hnat : (2203106437 : ℕ)^4347*50000000000000^3323 ≤ 17114033419023^3323*5000000000^4347 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2203106437 5000000000 17114033419023 50000000000000 4347 3323 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4347/1024 : ℝ)) 4347 3323 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4139548609/10000000000 : ℝ), (550776517/1250000000 : ℝ), (2203106437/5000000000 : ℝ)] ![(15771936899367/50000000000000 : ℝ), (17114029669271/50000000000000 : ℝ), (17114033419023/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4139548609/10000000000 : ℝ)|^4347 ≤ (15771936899367/50000000000000 : ℝ)^3323
        have hw : |(4139548609/10000000000 : ℝ)|=(4139548609/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(550776517/1250000000 : ℝ)|^4347 ≤ (17114029669271/50000000000000 : ℝ)^3323
        have hw : |(550776517/1250000000 : ℝ)|=(550776517/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2203106437/5000000000 : ℝ)|^4347 ≤ (17114033419023/50000000000000 : ℝ)^3323
        have hw : |(2203106437/5000000000 : ℝ)|=(2203106437/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1387_box (p A d : ℝ) (hA : A ≤ 3) (hpa : (2173/512 : ℝ) ≤ p) (hpb : p ≤ (4347/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (156504483/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (7367/50000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (2813/25000 : ℝ)*pair X i i ≤ pair X i h) :
    -(15719/25000 : ℝ) ≤ X 0 0 ∧ X 0 0 ≤ -(59029/100000 : ℝ) ∧ (40107/50000 : ℝ) ≤ X 0 1 ∧ X 0 1 ≤ (42263/50000 : ℝ) := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (7367/50000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (2813/25000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (7367/50000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (2813/25000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (7367/50000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (2813/25000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (7367/50000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (2813/25000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (7367/50000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (2813/25000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (7367/50000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (2813/25000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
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
  have hpowlo : (2813/25000 : ℝ) ^ (2173/512 : ℝ) ≤ (1880682664292861/20000000000000000000 : ℝ) := by
    have hpowers : (2813/25000 : ℝ)^2173 ≤ (1880682664292861/20000000000000000000 : ℝ)^512 := by
      have hnat : (2813 : ℕ)^2173*20000000000000000000^512 ≤ 1880682664292861^512*25000^2173 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2813 25000 1880682664292861 20000000000000000000 2173 512 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (2813/25000 : ℝ)) (X := (1880682664292861/20000000000000000000 : ℝ)) (by norm_num) (by norm_num) 2173 512 (by norm_num) hpowers
    exact h
  have hpowhi : (7367/50000 : ℝ) ^ (2173/512 : ℝ) ≤ (14764065181773179/50000000000000000000 : ℝ) := by
    have hpowers : (7367/50000 : ℝ)^2173 ≤ (14764065181773179/50000000000000000000 : ℝ)^512 := by
      have hnat : (7367 : ℕ)^2173*50000000000000000000^512 ≤ 14764065181773179^512*50000^2173 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        7367 50000 14764065181773179 50000000000000000000 2173 512 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (7367/50000 : ℝ)) (X := (14764065181773179/50000000000000000000 : ℝ)) (by norm_num) (by norm_num) 2173 512 (by norm_num) hpowers
    exact h
  have hcorner00 : (10001880682664292861/10000000000000000000 : ℝ) ≤ (10000443092646043/10000000000000000 : ℝ) ^ (2173/512 : ℝ) := by
    have hpowers : (10001880682664292861/10000000000000000000 : ℝ)^512 ≤ (10000443092646043/10000000000000000 : ℝ)^2173 := by
      have hnat : (10001880682664292861 : ℕ)^512*10000000000000000^2173 ≤ 10000443092646043^2173*10000000000000000000^512 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        10001880682664292861 10000000000000000000 10000443092646043 10000000000000000 512 2173 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10000443092646043/10000000000000000 : ℝ)) (X := (10001880682664292861/10000000000000000000 : ℝ)) (by norm_num) 2173 512 (by norm_num) hpowers
    exact h
  have hcorner10 : (100038931543685010663/100000000000000000000 : ℝ) ≤ (625057322782929/625000000000000 : ℝ) ^ (2173/512 : ℝ) := by
    have hpowers : (100038931543685010663/100000000000000000000 : ℝ)^512 ≤ (625057322782929/625000000000000 : ℝ)^2173 := by
      have hnat : (100038931543685010663 : ℕ)^512*625000000000000^2173 ≤ 625057322782929^2173*100000000000000000000^512 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        100038931543685010663 100000000000000000000 625057322782929 625000000000000 512 2173 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (625057322782929/625000000000000 : ℝ)) (X := (100038931543685010663/100000000000000000000 : ℝ)) (by norm_num) 2173 512 (by norm_num) hpowers
    exact h
  have hcorner11 : (25014764065181773179/25000000000000000000 : ℝ) ≤ (2000278247281537/2000000000000000 : ℝ) ^ (2173/512 : ℝ) := by
    have hpowers : (25014764065181773179/25000000000000000000 : ℝ)^512 ≤ (2000278247281537/2000000000000000 : ℝ)^2173 := by
      have hnat : (25014764065181773179 : ℕ)^512*2000000000000000^2173 ≤ 2000278247281537^2173*25000000000000000000^512 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        25014764065181773179 25000000000000000000 2000278247281537 2000000000000000 512 2173 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2000278247281537/2000000000000000 : ℝ)) (X := (25014764065181773179/25000000000000000000 : ℝ)) (by norm_num) 2173 512 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(1880682664292861/20000000000000000000 : ℝ) ≤ ((17405437167493762971/17410000000000000000 : ℝ)+2*(474071880821/348200000000000 : ℝ)*(2813/25000 : ℝ))^(2173/512 : ℝ) := by
    rw [show (17405437167493762971/17410000000000000000 : ℝ)+2*(474071880821/348200000000000 : ℝ)*(2813/25000 : ℝ)=(10000443092646043/10000000000000000 : ℝ) by norm_num, show 1+2*(1880682664292861/20000000000000000000 : ℝ)=(10001880682664292861/10000000000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(14764065181773179/50000000000000000000 : ℝ)+(1880682664292861/20000000000000000000 : ℝ) ≤ ((17405437167493762971/17410000000000000000 : ℝ)+(474071880821/348200000000000 : ℝ)*((7367/50000 : ℝ)+(2813/25000 : ℝ)))^(2173/512 : ℝ) := by
    rw [show (17405437167493762971/17410000000000000000 : ℝ)+(474071880821/348200000000000 : ℝ)*((7367/50000 : ℝ)+(2813/25000 : ℝ))=(625057322782929/625000000000000 : ℝ) by norm_num, show 1+(14764065181773179/50000000000000000000 : ℝ)+(1880682664292861/20000000000000000000 : ℝ)=(100038931543685010663/100000000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(14764065181773179/50000000000000000000 : ℝ) ≤ ((17405437167493762971/17410000000000000000 : ℝ)+2*(474071880821/348200000000000 : ℝ)*(7367/50000 : ℝ))^(2173/512 : ℝ) := by
    rw [show (17405437167493762971/17410000000000000000 : ℝ)+2*(474071880821/348200000000000 : ℝ)*(7367/50000 : ℝ)=(2000278247281537/2000000000000000 : ℝ) by norm_num, show 1+2*(14764065181773179/50000000000000000000 : ℝ)=(25014764065181773179/25000000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (17405437167493762971/17410000000000000000 : ℝ)*(X 1 0+X 2 0)+(474071880821/348200000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (2173/512 : ℝ)) (lo := (2813/25000 : ℝ)) (hi := (7367/50000 : ℝ)) (c := (17405437167493762971/17410000000000000000 : ℝ)) (alpha := (474071880821/348200000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (17405437167493762971/17410000000000000000 : ℝ)*(X 0 1+X 2 1)+(474071880821/348200000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (2173/512 : ℝ)) (lo := (2813/25000 : ℝ)) (hi := (7367/50000 : ℝ)) (c := (17405437167493762971/17410000000000000000 : ℝ)) (alpha := (474071880821/348200000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (17405437167493762971/17410000000000000000 : ℝ)*(X 0 2+X 1 2)+(474071880821/348200000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (2173/512 : ℝ)) (lo := (2813/25000 : ℝ)) (hi := (7367/50000 : ℝ)) (c := (17405437167493762971/17410000000000000000 : ℝ)) (alpha := (474071880821/348200000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-1841958263/10000000000 : ℝ)*X 0 0+(1347011807/2500000000 : ℝ)*X 0 1+(1077609443/2000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1387_box_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((2642851151/5000000000 : ℝ)*X 1 0+(-1982384677/10000000000 : ℝ)*X 1 1+(215521891/400000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1387_box_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((5285702463/10000000000 : ℝ)*X 2 0+(5388047139/10000000000 : ℝ)*X 2 1+(-991192323/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1387_box_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((89243281/200000000 : ℝ)*X 0 0+(2122598551/5000000000 : ℝ)*X 0 1+(530649603/1250000000 : ℝ)*X 0 2+(89243281/200000000 : ℝ)*X 1 0+(2122598551/5000000000 : ℝ)*X 1 1+(530649603/1250000000 : ℝ)*X 1 2+(89243281/200000000 : ℝ)*X 2 0+(2122598551/5000000000 : ℝ)*X 2 1+(530649603/1250000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1387_box_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-1086117081/5000000000 : ℝ)*X 0 0+(2632917913/5000000000 : ℝ)*X 0 1+(1053166877/2000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1387_box_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((5371379941/10000000000 : ℝ)*X 1 0+(-2031729427/10000000000 : ℝ)*X 1 1+(5265835007/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1387_box_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((5371379841/10000000000 : ℝ)*X 2 0+(526583477/1000000000 : ℝ)*X 2 1+(-2031729879/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1387_box_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((4166826711/10000000000 : ℝ)*X 0 0+(1098203441/2500000000 : ℝ)*X 0 1+(2196406603/5000000000 : ℝ)*X 0 2+(4166826711/10000000000 : ℝ)*X 1 0+(1098203441/2500000000 : ℝ)*X 1 1+(2196406603/5000000000 : ℝ)*X 1 2+(4166826711/10000000000 : ℝ)*X 2 0+(1098203441/2500000000 : ℝ)*X 2 1+(2196406603/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1387_box_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp8 : ((-2102765201/10000000000 : ℝ)*X 0 0+(259074663/500000000 : ℝ)*X 0 1+(1350511313/2500000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1387_box_8 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp9 : ((527588449/1000000000 : ℝ)*X 1 0+(-49415087/250000000 : ℝ)*X 1 1+(5402045119/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1387_box_9 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp10 : ((5275883843/10000000000 : ℝ)*X 2 0+(5402045727/10000000000 : ℝ)*X 2 1+(-988301763/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1387_box_10 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp11 : ((4495434249/10000000000 : ℝ)*X 0 0+(2114137137/5000000000 : ℝ)*X 0 1+(4228274919/10000000000 : ℝ)*X 0 2+(4495434249/10000000000 : ℝ)*X 1 0+(2114137137/5000000000 : ℝ)*X 1 1+(4228274919/10000000000 : ℝ)*X 1 2+(4495434249/10000000000 : ℝ)*X 2 0+(2114137137/5000000000 : ℝ)*X 2 1+(4228274919/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1387_box_11 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp12 : ((-1911680587/10000000000 : ℝ)*X 0 0+(2735140433/5000000000 : ℝ)*X 0 1+(5254733137/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1387_box_12 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp13 : ((5379161663/10000000000 : ℝ)*X 1 0+(-1018054929/5000000000 : ℝ)*X 1 1+(1050946551/2000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1387_box_13 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp14 : ((215166483/400000000 : ℝ)*X 2 0+(2627366139/5000000000 : ℝ)*X 2 1+(-2036109943/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1387_box_14 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp15 : ((4139548609/10000000000 : ℝ)*X 0 0+(550776517/1250000000 : ℝ)*X 0 1+(2203106437/5000000000 : ℝ)*X 0 2+(4139548609/10000000000 : ℝ)*X 1 0+(550776517/1250000000 : ℝ)*X 1 1+(2203106437/5000000000 : ℝ)*X 1 2+(4139548609/10000000000 : ℝ)*X 2 0+(550776517/1250000000 : ℝ)*X 2 1+(2203106437/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1387_box_15 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  refine ⟨?_,?_,?_,?_⟩
  ·
    have hcertificate_margin : (-15719/25000 : ℝ) ≤ (-273655698155276303879461342597047/435250000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (231781591/100000000000000 : ℝ)*(upper0) + (120953543/100000000000000 : ℝ)*(upper1) + (26490941/6250000000000 : ℝ)*(upper3) + (1485358840022919/50000000000000 : ℝ)*(major0) + (1485358840022919/50000000000000 : ℝ)*(major1) + (1485358840022919/50000000000000 : ℝ)*(major2) + (3618222429/25000000000000 : ℝ)*(sp1) + (9729295059/100000000000000 : ℝ)*(sp2) + (14968427317/100000000000000 : ℝ)*(sp3) + (4064216007776019/100000000000000 : ℝ)*(sp4) + (4064210841762631/100000000000000 : ℝ)*(sp5) + (508026948169661/12500000000000 : ℝ)*(sp6) + (94907640881637/5000000000000 : ℝ)*(sp7) + (1163359541/12500000000000 : ℝ)*(sp8) + (1898167786060057/100000000000000 : ℝ)*(f.failure) + (1016056328663087/25000000000000 : ℝ)*(f.sum) + (6462259130779/8705000000000000000000000000 : ℝ)*base65 + (9339338131524482349/870500000000000000000000000000000 : ℝ)*base67 + (1351567425321017651/870500000000000000000000000000000 : ℝ)*base70 + (5747734934611982349/870500000000000000000000000000000 : ℝ)*base71 + (13325325776813/4352500000000000000000000000 : ℝ)*base74 + (238493326014017651/870500000000000000000000000000000 : ℝ)*base76 + (7083473205210982349/870500000000000000000000000000000 : ℝ)*base77 + (3650025220840982349/870500000000000000000000000000000 : ℝ)*base79 + (123396183553811/8705000000000000000000000000 : ℝ)*base82 + (1/100000000000000 : ℝ)*base84 + (1/100000000000000 : ℝ)*base86 + (1/100000000000000 : ℝ)*base88 + (27735531/10000000000000000000000 : ℝ)*base89 + (27735531/10000000000000000000000 : ℝ)*base91 + (27735531/10000000000000000000000 : ℝ)*base93 + hcertificate_margin
  ·
    have hcertificate_margin : (59029/100000 : ℝ) ≤ (128468129122528035533027754672111/217625000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (10941119/100000000000000 : ℝ)*(upper3) + (68360157/100000000000000 : ℝ)*(upper4) + (3935223/12500000000000 : ℝ)*(lower5) + (1520447507893553/50000000000000 : ℝ)*(major0) + (1520447507893553/50000000000000 : ℝ)*(major1) + (1520447507893553/50000000000000 : ℝ)*(major2) + (64360992142807/1562500000000 : ℝ)*(sp0) + (2059551737535481/50000000000000 : ℝ)*(sp1) + (4119103236664813/100000000000000 : ℝ)*(sp2) + (971503637253011/50000000000000 : ℝ)*(sp3) + (506731087/50000000000000 : ℝ)*(sp5) + (1251868323/100000000000000 : ℝ)*(sp6) + (975159967/100000000000000 : ℝ)*(sp7) + (61962093/6250000000000 : ℝ)*(sp8) + (1943008249665989/100000000000000 : ℝ)*(f.failure) + (257444030533321/6250000000000 : ℝ)*(f.sum) + (769188848967/136015625000000000000000000 : ℝ)*base65 + (17867960998983675963/870500000000000000000000000000000 : ℝ)*base67 + (904460496598675963/870500000000000000000000000000000 : ℝ)*base69 + (8451698744434175963/870500000000000000000000000000000 : ℝ)*base71 + (72868904792713/8705000000000000000000000000 : ℝ)*base73 + (4117153221277324037/870500000000000000000000000000000 : ℝ)*base76 + (6810279762552175963/870500000000000000000000000000000 : ℝ)*base77 + (12743828826027175963/870500000000000000000000000000000 : ℝ)*base79 + (9364845752719/4352500000000000000000000000 : ℝ)*base81 + (68871313/10000000000000000000000 : ℝ)*base90 + (68871313/10000000000000000000000 : ℝ)*base92 + (68871313/10000000000000000000000 : ℝ)*base94 + hcertificate_margin
  ·
    have hcertificate_margin : (40107/50000 : ℝ) ≤ (349140786174455879971070601686571/435250000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (2312681/10000000000000 : ℝ)*(lower1) + (7924431/4000000000000 : ℝ)*(upper2) + (75773333/100000000000000 : ℝ)*(lower3) + (37738219/100000000000000 : ℝ)*(lower5) + (1675488809576133/50000000000000 : ℝ)*(major0) + (1675488809576133/50000000000000 : ℝ)*(major1) + (1675488809576133/50000000000000 : ℝ)*(major2) + (2734925007/50000000000000 : ℝ)*(sp0) + (48501764231/50000000000000 : ℝ)*(sp2) + (12657009261/20000000000000 : ℝ)*(sp3) + (4534072629350991/100000000000000 : ℝ)*(sp8) + (906815619840201/20000000000000 : ℝ)*(sp9) + (141686909239767/3125000000000 : ℝ)*(sp10) + (428215027580741/20000000000000 : ℝ)*(sp11) + (214113842295001/10000000000000 : ℝ)*(f.failure) + (906815619840201/20000000000000 : ℝ)*(f.sum) + (11066081634183/8705000000000000000000000000 : ℝ)*base65 + (1053101275534421143/870500000000000000000000000000000 : ℝ)*base67 + (2377879437628078857/870500000000000000000000000000000 : ℝ)*base70 + (14508624244667921143/870500000000000000000000000000000 : ℝ)*base71 + (57097532590207/8705000000000000000000000000 : ℝ)*base74 + (7328142084164578857/870500000000000000000000000000000 : ℝ)*base76 + (6047019484883921143/870500000000000000000000000000000 : ℝ)*base77 + (6675392788627421143/870500000000000000000000000000000 : ℝ)*base79 + (18550767984101/4352500000000000000000000000 : ℝ)*base82 + (1/100000000000000 : ℝ)*base87 + (4989483/1000000000000000000000 : ℝ)*base89 + (4989483/1000000000000000000000 : ℝ)*base91 + (4989483/1000000000000000000000 : ℝ)*base93 + hcertificate_margin
  ·
    have hcertificate_margin : (-42263/50000 : ℝ) ≤ (-14715507462448994533296852419421/17410000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (1841071/50000000000000 : ℝ)*(lower1) + (23982103/12500000000000 : ℝ)*(lower3) + (28032627/50000000000000 : ℝ)*(lower4) + (63919843/100000000000000 : ℝ)*(upper5) + (67759526169439/2000000000000 : ℝ)*(major0) + (67759526169439/2000000000000 : ℝ)*(major1) + (67759526169439/2000000000000 : ℝ)*(major2) + (9865187221/100000000000000 : ℝ)*(sp4) + (63530957723/20000000000000 : ℝ)*(sp6) + (17433581749/100000000000000 : ℝ)*(sp7) + (4639338106092047/100000000000000 : ℝ)*(sp12) + (1159836992819817/25000000000000 : ℝ)*(sp13) + (4639030316490653/100000000000000 : ℝ)*(sp14) + (2164761647201483/100000000000000 : ℝ)*(sp15) + (16912336568619/781250000000 : ℝ)*(f.failure) + (1159836992819817/25000000000000 : ℝ)*(f.sum) + (18474777449/3482000000000000000000000 : ℝ)*base65 + (490484985671953269/34820000000000000000000000000000 : ℝ)*base67 + (179706673813793269/34820000000000000000000000000000 : ℝ)*base69 + (483509000697593269/34820000000000000000000000000000 : ℝ)*base71 + (1830514246983/348200000000000000000000000 : ℝ)*base73 + (3358422460673269/34820000000000000000000000000000 : ℝ)*base75 + (206878289638673269/34820000000000000000000000000000 : ℝ)*base77 + (330539704402433269/34820000000000000000000000000000 : ℝ)*base79 + (1879522682743/1741000000000000000000000000 : ℝ)*base81 + (318523/78125000000000000000 : ℝ)*base90 + (318523/78125000000000000000 : ℝ)*base92 + (318523/78125000000000000000 : ℝ)*base94 + hcertificate_margin
theorem rectangle_w1387_box (p A d : ℝ) (hA : A ≤ 3) (hpa : (2173/512 : ℝ) ≤ p) (hpb : p ≤ (4347/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (156504483/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (7367/50000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (2813/25000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(15719/25000 : ℝ) ≤ X j i ∧ X j i ≤ -(59029/100000 : ℝ) else (40107/50000 : ℝ) ≤ X j i ∧ X j i ≤ (42263/50000 : ℝ) := by
  exact frame_box_of_interval_base (base_rectangle_w1387_box p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
theorem rectangle_block_w1387_b2 (p A d : ℝ) (hA : A ≤ 3) (hpa : (2173/512 : ℝ) ≤ p) (hpb : p ≤ (4347/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (156504483/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (737/5000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (5623/50000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(15719/25000 : ℝ) ≤ X j i ∧ X j i ≤ -(59029/100000 : ℝ) else (40107/50000 : ℝ) ≤ X j i ∧ X j i ≤ (42263/50000 : ℝ) := by
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have h0 := rectangle_w1387_s6 p A d hA hpa hpb X hX hsign hratio hlower
  have h1 := rectangle_w1387_s7 p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h0 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h0 i h hih).1; nlinarith only [hh,hmain i])
  have h2 := rectangle_w1387_box p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h1 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h1 i h hih).1; nlinarith only [hh,hmain i])
  exact h2
end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem solution (p A d : ℝ) (hA : A ≤ 3) (hpa : (2173/512 : ℝ) ≤ p) (hpb : p ≤ (4347/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (156504483/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (737/5000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (5623/50000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(15719/25000 : ℝ) ≤ X j i ∧ X j i ≤ -(59029/100000 : ℝ) else (40107/50000 : ℝ) ≤ X j i ∧ X j i ≤ (42263/50000 : ℝ) := by
  exact HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1387_b2 p A d hA hpa hpb X hX hsign hratio hlower

#print axioms solution
