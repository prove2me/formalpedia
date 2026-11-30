-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c308054_s4
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T21:37:02.337137+00:00
-- url     : https://prove2.me/submissions/3f07b443-c510-4abb-b445-46b9991f5666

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
theorem collision_support_c308054_s4_s4_0 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-1752392419/10000000000 : ℝ)*x 0 + (70836867/156250000 : ℝ)*x 1 + (-777980099/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1752392419/10000000000 : ℝ)^69 ≤ (64740147143/625000000000 : ℝ)^53 := by
    have hnat : (1752392419 : ℕ)^69*625000000000^53 ≤ 64740147143^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1752392419 10000000000 64740147143 625000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (70836867/156250000 : ℝ)^69 ≤ (35704494331871/100000000000000 : ℝ)^53 := by
    have hnat : (70836867 : ℕ)^69*100000000000000^53 ≤ 35704494331871^53*156250000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      70836867 156250000 35704494331871 100000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (777980099/1250000000 : ℝ)^69 ≤ (2696854105163/5000000000000 : ℝ)^53 := by
    have hnat : (777980099 : ℕ)^69*5000000000000^53 ≤ 2696854105163^53*1250000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      777980099 1250000000 2696854105163 5000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (69/16 : ℝ)) 69 53 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1752392419/10000000000 : ℝ), (70836867/156250000 : ℝ), (-777980099/1250000000 : ℝ)] ![(64740147143/625000000000 : ℝ), (35704494331871/100000000000000 : ℝ), (2696854105163/5000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1752392419/10000000000 : ℝ)|^69 ≤ (64740147143/625000000000 : ℝ)^53
        have hw : |(-1752392419/10000000000 : ℝ)|=(1752392419/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(70836867/156250000 : ℝ)|^69 ≤ (35704494331871/100000000000000 : ℝ)^53
        have hw : |(70836867/156250000 : ℝ)|=(70836867/156250000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-777980099/1250000000 : ℝ)|^69 ≤ (2696854105163/5000000000000 : ℝ)^53
        have hw : |(-777980099/1250000000 : ℝ)|=(777980099/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c308054_s4_s4_1 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ)) (x : Fin 3 → ℝ) :
    (5455343679/10000000000 : ℝ)*x 0 + (-538157669/2000000000 : ℝ)*x 1 + (-2303688287/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5455343679/10000000000 : ℝ)^69 ≤ (11358270232561/25000000000000 : ℝ)^53 := by
    have hnat : (5455343679 : ℕ)^69*25000000000000^53 ≤ 11358270232561^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5455343679 10000000000 11358270232561 25000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (538157669/2000000000 : ℝ)^69 ≤ (18103714842007/100000000000000 : ℝ)^53 := by
    have hnat : (538157669 : ℕ)^69*100000000000000^53 ≤ 18103714842007^53*2000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      538157669 2000000000 18103714842007 100000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2303688287/5000000000 : ℝ)^69 ≤ (18231602108407/50000000000000 : ℝ)^53 := by
    have hnat : (2303688287 : ℕ)^69*50000000000000^53 ≤ 18231602108407^53*5000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2303688287 5000000000 18231602108407 50000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (69/16 : ℝ)) 69 53 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5455343679/10000000000 : ℝ), (-538157669/2000000000 : ℝ), (-2303688287/5000000000 : ℝ)] ![(11358270232561/25000000000000 : ℝ), (18103714842007/100000000000000 : ℝ), (18231602108407/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5455343679/10000000000 : ℝ)|^69 ≤ (11358270232561/25000000000000 : ℝ)^53
        have hw : |(5455343679/10000000000 : ℝ)|=(5455343679/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-538157669/2000000000 : ℝ)|^69 ≤ (18103714842007/100000000000000 : ℝ)^53
        have hw : |(-538157669/2000000000 : ℝ)|=(538157669/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2303688287/5000000000 : ℝ)|^69 ≤ (18231602108407/50000000000000 : ℝ)^53
        have hw : |(-2303688287/5000000000 : ℝ)|=(2303688287/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c308054_s4_s4_2 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ)) (x : Fin 3 → ℝ) :
    (1015751273/2000000000 : ℝ)*x 0 + (506681807/1000000000 : ℝ)*x 1 + (1301590467/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1015751273/2000000000 : ℝ)^69 ≤ (41393239733407/100000000000000 : ℝ)^53 := by
    have hnat : (1015751273 : ℕ)^69*100000000000000^53 ≤ 41393239733407^53*2000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1015751273 2000000000 41393239733407 100000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (506681807/1000000000 : ℝ)^69 ≤ (41266610679637/100000000000000 : ℝ)^53 := by
    have hnat : (506681807 : ℕ)^69*100000000000000^53 ≤ 41266610679637^53*1000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      506681807 1000000000 41266610679637 100000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1301590467/5000000000 : ℝ)^69 ≤ (17340149570653/100000000000000 : ℝ)^53 := by
    have hnat : (1301590467 : ℕ)^69*100000000000000^53 ≤ 17340149570653^53*5000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1301590467 5000000000 17340149570653 100000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (69/16 : ℝ)) 69 53 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1015751273/2000000000 : ℝ), (506681807/1000000000 : ℝ), (1301590467/5000000000 : ℝ)] ![(41393239733407/100000000000000 : ℝ), (41266610679637/100000000000000 : ℝ), (17340149570653/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1015751273/2000000000 : ℝ)|^69 ≤ (41393239733407/100000000000000 : ℝ)^53
        have hw : |(1015751273/2000000000 : ℝ)|=(1015751273/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(506681807/1000000000 : ℝ)|^69 ≤ (41266610679637/100000000000000 : ℝ)^53
        have hw : |(506681807/1000000000 : ℝ)|=(506681807/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1301590467/5000000000 : ℝ)|^69 ≤ (17340149570653/100000000000000 : ℝ)^53
        have hw : |(1301590467/5000000000 : ℝ)|=(1301590467/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c308054_s4_s4_6 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ)) (x : Fin 3 → ℝ) :
    (5071912237/10000000000 : ℝ)*x 0 + (2530960423/5000000000 : ℝ)*x 1 + (-654382093/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5071912237/10000000000 : ℝ)^69 ≤ (41320633316277/100000000000000 : ℝ)^53 := by
    have hnat : (5071912237 : ℕ)^69*100000000000000^53 ≤ 41320633316277^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5071912237 10000000000 41320633316277 100000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2530960423/5000000000 : ℝ)^69 ≤ (20607346020171/50000000000000 : ℝ)^53 := by
    have hnat : (2530960423 : ℕ)^69*50000000000000^53 ≤ 20607346020171^53*5000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2530960423 5000000000 20607346020171 50000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (654382093/2500000000 : ℝ)^69 ≤ (8732337314021/50000000000000 : ℝ)^53 := by
    have hnat : (654382093 : ℕ)^69*50000000000000^53 ≤ 8732337314021^53*2500000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      654382093 2500000000 8732337314021 50000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (69/16 : ℝ)) 69 53 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5071912237/10000000000 : ℝ), (2530960423/5000000000 : ℝ), (-654382093/2500000000 : ℝ)] ![(41320633316277/100000000000000 : ℝ), (20607346020171/50000000000000 : ℝ), (8732337314021/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5071912237/10000000000 : ℝ)|^69 ≤ (41320633316277/100000000000000 : ℝ)^53
        have hw : |(5071912237/10000000000 : ℝ)|=(5071912237/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2530960423/5000000000 : ℝ)|^69 ≤ (20607346020171/50000000000000 : ℝ)^53
        have hw : |(2530960423/5000000000 : ℝ)|=(2530960423/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-654382093/2500000000 : ℝ)|^69 ≤ (8732337314021/50000000000000 : ℝ)^53
        have hw : |(-654382093/2500000000 : ℝ)|=(654382093/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c308054_s4_s4_7 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-420995381/2500000000 : ℝ)*x 0 + (4241614629/10000000000 : ℝ)*x 1 + (-130613197/200000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (420995381/2500000000 : ℝ)^69 ≤ (983509995517/10000000000000 : ℝ)^53 := by
    have hnat : (420995381 : ℕ)^69*10000000000000^53 ≤ 983509995517^53*2500000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      420995381 2500000000 983509995517 10000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4241614629/10000000000 : ℝ)^69 ≤ (8185171964949/25000000000000 : ℝ)^53 := by
    have hnat : (4241614629 : ℕ)^69*25000000000000^53 ≤ 8185171964949^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4241614629 10000000000 8185171964949 25000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (130613197/200000000 : ℝ)^69 ≤ (57424212180189/100000000000000 : ℝ)^53 := by
    have hnat : (130613197 : ℕ)^69*100000000000000^53 ≤ 57424212180189^53*200000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      130613197 200000000 57424212180189 100000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (69/16 : ℝ)) 69 53 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-420995381/2500000000 : ℝ), (4241614629/10000000000 : ℝ), (-130613197/200000000 : ℝ)] ![(983509995517/10000000000000 : ℝ), (8185171964949/25000000000000 : ℝ), (57424212180189/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-420995381/2500000000 : ℝ)|^69 ≤ (983509995517/10000000000000 : ℝ)^53
        have hw : |(-420995381/2500000000 : ℝ)|=(420995381/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4241614629/10000000000 : ℝ)|^69 ≤ (8185171964949/25000000000000 : ℝ)^53
        have hw : |(4241614629/10000000000 : ℝ)|=(4241614629/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-130613197/200000000 : ℝ)|^69 ≤ (57424212180189/100000000000000 : ℝ)^53
        have hw : |(-130613197/200000000 : ℝ)|=(130613197/200000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c308054_s4_s4_8 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ)) (x : Fin 3 → ℝ) :
    (1068513081/2000000000 : ℝ)*x 0 + (-1103621031/5000000000 : ℝ)*x 1 + (-2558406379/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1068513081/2000000000 : ℝ)^69 ≤ (44214133921749/100000000000000 : ℝ)^53 := by
    have hnat : (1068513081 : ℕ)^69*100000000000000^53 ≤ 44214133921749^53*2000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1068513081 2000000000 44214133921749 100000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1103621031/5000000000 : ℝ)^69 ≤ (3497091071977/25000000000000 : ℝ)^53 := by
    have hnat : (1103621031 : ℕ)^69*25000000000000^53 ≤ 3497091071977^53*5000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1103621031 5000000000 3497091071977 25000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2558406379/5000000000 : ℝ)^69 ≤ (41797501774873/100000000000000 : ℝ)^53 := by
    have hnat : (2558406379 : ℕ)^69*100000000000000^53 ≤ 41797501774873^53*5000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2558406379 5000000000 41797501774873 100000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (69/16 : ℝ)) 69 53 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1068513081/2000000000 : ℝ), (-1103621031/5000000000 : ℝ), (-2558406379/5000000000 : ℝ)] ![(44214133921749/100000000000000 : ℝ), (3497091071977/25000000000000 : ℝ), (41797501774873/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1068513081/2000000000 : ℝ)|^69 ≤ (44214133921749/100000000000000 : ℝ)^53
        have hw : |(1068513081/2000000000 : ℝ)|=(1068513081/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1103621031/5000000000 : ℝ)|^69 ≤ (3497091071977/25000000000000 : ℝ)^53
        have hw : |(-1103621031/5000000000 : ℝ)|=(1103621031/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2558406379/5000000000 : ℝ)|^69 ≤ (41797501774873/100000000000000 : ℝ)^53
        have hw : |(-2558406379/5000000000 : ℝ)|=(2558406379/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c308054_s4_s4_9 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ)) (x : Fin 3 → ℝ) :
    (4919583993/10000000000 : ℝ)*x 0 + (701290873/1250000000 : ℝ)*x 1 + (2106999383/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4919583993/10000000000 : ℝ)^69 ≤ (4964044196301/12500000000000 : ℝ)^53 := by
    have hnat : (4919583993 : ℕ)^69*12500000000000^53 ≤ 4964044196301^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4919583993 10000000000 4964044196301 12500000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (701290873/1250000000 : ℝ)^69 ≤ (47120622445631/100000000000000 : ℝ)^53 := by
    have hnat : (701290873 : ℕ)^69*100000000000000^53 ≤ 47120622445631^53*1250000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      701290873 1250000000 47120622445631 100000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2106999383/10000000000 : ℝ)^69 ≤ (2633404793347/20000000000000 : ℝ)^53 := by
    have hnat : (2106999383 : ℕ)^69*20000000000000^53 ≤ 2633404793347^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2106999383 10000000000 2633404793347 20000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (69/16 : ℝ)) 69 53 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4919583993/10000000000 : ℝ), (701290873/1250000000 : ℝ), (2106999383/10000000000 : ℝ)] ![(4964044196301/12500000000000 : ℝ), (47120622445631/100000000000000 : ℝ), (2633404793347/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4919583993/10000000000 : ℝ)|^69 ≤ (4964044196301/12500000000000 : ℝ)^53
        have hw : |(4919583993/10000000000 : ℝ)|=(4919583993/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(701290873/1250000000 : ℝ)|^69 ≤ (47120622445631/100000000000000 : ℝ)^53
        have hw : |(701290873/1250000000 : ℝ)|=(701290873/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2106999383/10000000000 : ℝ)|^69 ≤ (2633404793347/20000000000000 : ℝ)^53
        have hw : |(2106999383/10000000000 : ℝ)|=(2106999383/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c308054_s4_s4_13 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ)) (x : Fin 3 → ℝ) :
    (2508284743/5000000000 : ℝ)*x 0 + (5605249667/10000000000 : ℝ)*x 1 + (-1987128183/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2508284743/5000000000 : ℝ)^69 ≤ (20367307299391/50000000000000 : ℝ)^53 := by
    have hnat : (2508284743 : ℕ)^69*50000000000000^53 ≤ 20367307299391^53*5000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2508284743 5000000000 20367307299391 50000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5605249667/10000000000 : ℝ)^69 ≤ (4706511247433/10000000000000 : ℝ)^53 := by
    have hnat : (5605249667 : ℕ)^69*10000000000000^53 ≤ 4706511247433^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5605249667 10000000000 4706511247433 10000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1987128183/10000000000 : ℝ)^69 ≤ (488010916479/4000000000000 : ℝ)^53 := by
    have hnat : (1987128183 : ℕ)^69*4000000000000^53 ≤ 488010916479^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1987128183 10000000000 488010916479 4000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (69/16 : ℝ)) 69 53 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2508284743/5000000000 : ℝ), (5605249667/10000000000 : ℝ), (-1987128183/10000000000 : ℝ)] ![(20367307299391/50000000000000 : ℝ), (4706511247433/10000000000000 : ℝ), (488010916479/4000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2508284743/5000000000 : ℝ)|^69 ≤ (20367307299391/50000000000000 : ℝ)^53
        have hw : |(2508284743/5000000000 : ℝ)|=(2508284743/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5605249667/10000000000 : ℝ)|^69 ≤ (4706511247433/10000000000000 : ℝ)^53
        have hw : |(5605249667/10000000000 : ℝ)|=(5605249667/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1987128183/10000000000 : ℝ)|^69 ≤ (488010916479/4000000000000 : ℝ)^53
        have hw : |(-1987128183/10000000000 : ℝ)|=(1987128183/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c308054_s4_s4_14 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-1352695291/10000000000 : ℝ)*x 0 + (4517219923/10000000000 : ℝ)*x 1 + (-6499541719/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1352695291/10000000000 : ℝ)^69 ≤ (1848675709813/25000000000000 : ℝ)^53 := by
    have hnat : (1352695291 : ℕ)^69*25000000000000^53 ≤ 1848675709813^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1352695291 10000000000 1848675709813 25000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4517219923/10000000000 : ℝ)^69 ≤ (8884263434907/25000000000000 : ℝ)^53 := by
    have hnat : (4517219923 : ℕ)^69*25000000000000^53 ≤ 8884263434907^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4517219923 10000000000 8884263434907 25000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (6499541719/10000000000 : ℝ)^69 ≤ (2282729736727/4000000000000 : ℝ)^53 := by
    have hnat : (6499541719 : ℕ)^69*4000000000000^53 ≤ 2282729736727^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6499541719 10000000000 2282729736727 4000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (69/16 : ℝ)) 69 53 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1352695291/10000000000 : ℝ), (4517219923/10000000000 : ℝ), (-6499541719/10000000000 : ℝ)] ![(1848675709813/25000000000000 : ℝ), (8884263434907/25000000000000 : ℝ), (2282729736727/4000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1352695291/10000000000 : ℝ)|^69 ≤ (1848675709813/25000000000000 : ℝ)^53
        have hw : |(-1352695291/10000000000 : ℝ)|=(1352695291/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4517219923/10000000000 : ℝ)|^69 ≤ (8884263434907/25000000000000 : ℝ)^53
        have hw : |(4517219923/10000000000 : ℝ)|=(4517219923/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-6499541719/10000000000 : ℝ)|^69 ≤ (2282729736727/4000000000000 : ℝ)^53
        have hw : |(-6499541719/10000000000 : ℝ)|=(6499541719/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c308054_s4_s4_15 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ)) (x : Fin 3 → ℝ) :
    (19849059/39062500 : ℝ)*x 0 + (-629239003/2500000000 : ℝ)*x 1 + (-5134243817/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (19849059/39062500 : ℝ)^69 ≤ (2588803676877/6250000000000 : ℝ)^53 := by
    have hnat : (19849059 : ℕ)^69*6250000000000^53 ≤ 2588803676877^53*39062500^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      19849059 39062500 2588803676877 6250000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (629239003/2500000000 : ℝ)^69 ≤ (8298085289001/50000000000000 : ℝ)^53 := by
    have hnat : (629239003 : ℕ)^69*50000000000000^53 ≤ 8298085289001^53*2500000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      629239003 2500000000 8298085289001 50000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5134243817/10000000000 : ℝ)^69 ≤ (10495742645353/25000000000000 : ℝ)^53 := by
    have hnat : (5134243817 : ℕ)^69*25000000000000^53 ≤ 10495742645353^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5134243817 10000000000 10495742645353 25000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (69/16 : ℝ)) 69 53 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(19849059/39062500 : ℝ), (-629239003/2500000000 : ℝ), (-5134243817/10000000000 : ℝ)] ![(2588803676877/6250000000000 : ℝ), (8298085289001/50000000000000 : ℝ), (10495742645353/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(19849059/39062500 : ℝ)|^69 ≤ (2588803676877/6250000000000 : ℝ)^53
        have hw : |(19849059/39062500 : ℝ)|=(19849059/39062500 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-629239003/2500000000 : ℝ)|^69 ≤ (8298085289001/50000000000000 : ℝ)^53
        have hw : |(-629239003/2500000000 : ℝ)|=(629239003/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-5134243817/10000000000 : ℝ)|^69 ≤ (10495742645353/25000000000000 : ℝ)^53
        have hw : |(-5134243817/10000000000 : ℝ)|=(5134243817/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c308054_s4_s4_16 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ)) (x : Fin 3 → ℝ) :
    (1126518227/2000000000 : ℝ)*x 0 + (4909878523/10000000000 : ℝ)*x 1 + (417913961/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1126518227/2000000000 : ℝ)^69 ≤ (23682106945637/50000000000000 : ℝ)^53 := by
    have hnat : (1126518227 : ℕ)^69*50000000000000^53 ≤ 23682106945637^53*2000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1126518227 2000000000 23682106945637 50000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4909878523/10000000000 : ℝ)^69 ≤ (9902596760439/25000000000000 : ℝ)^53 := by
    have hnat : (4909878523 : ℕ)^69*25000000000000^53 ≤ 9902596760439^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4909878523 10000000000 9902596760439 25000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (417913961/2000000000 : ℝ)^69 ≤ (1628174882101/12500000000000 : ℝ)^53 := by
    have hnat : (417913961 : ℕ)^69*12500000000000^53 ≤ 1628174882101^53*2000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      417913961 2000000000 1628174882101 12500000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (69/16 : ℝ)) 69 53 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1126518227/2000000000 : ℝ), (4909878523/10000000000 : ℝ), (417913961/2000000000 : ℝ)] ![(23682106945637/50000000000000 : ℝ), (9902596760439/25000000000000 : ℝ), (1628174882101/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1126518227/2000000000 : ℝ)|^69 ≤ (23682106945637/50000000000000 : ℝ)^53
        have hw : |(1126518227/2000000000 : ℝ)|=(1126518227/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4909878523/10000000000 : ℝ)|^69 ≤ (9902596760439/25000000000000 : ℝ)^53
        have hw : |(4909878523/10000000000 : ℝ)|=(4909878523/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(417913961/2000000000 : ℝ)|^69 ≤ (1628174882101/12500000000000 : ℝ)^53
        have hw : |(417913961/2000000000 : ℝ)|=(417913961/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c308054_s4_s4_20 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ)) (x : Fin 3 → ℝ) :
    (5589316213/10000000000 : ℝ)*x 0 + (2491267889/5000000000 : ℝ)*x 1 + (-2053542229/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5589316213/10000000000 : ℝ)^69 ≤ (23445505833547/50000000000000 : ℝ)^53 := by
    have hnat : (5589316213 : ℕ)^69*50000000000000^53 ≤ 23445505833547^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5589316213 10000000000 23445505833547 50000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2491267889/5000000000 : ℝ)^69 ≤ (40375201747531/100000000000000 : ℝ)^53 := by
    have hnat : (2491267889 : ℕ)^69*100000000000000^53 ≤ 40375201747531^53*5000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2491267889 5000000000 40375201747531 100000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2053542229/10000000000 : ℝ)^69 ≤ (3183446643787/25000000000000 : ℝ)^53 := by
    have hnat : (2053542229 : ℕ)^69*25000000000000^53 ≤ 3183446643787^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2053542229 10000000000 3183446643787 25000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (69/16 : ℝ)) 69 53 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5589316213/10000000000 : ℝ), (2491267889/5000000000 : ℝ), (-2053542229/10000000000 : ℝ)] ![(23445505833547/50000000000000 : ℝ), (40375201747531/100000000000000 : ℝ), (3183446643787/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5589316213/10000000000 : ℝ)|^69 ≤ (23445505833547/50000000000000 : ℝ)^53
        have hw : |(5589316213/10000000000 : ℝ)|=(5589316213/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2491267889/5000000000 : ℝ)|^69 ≤ (40375201747531/100000000000000 : ℝ)^53
        have hw : |(2491267889/5000000000 : ℝ)|=(2491267889/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2053542229/10000000000 : ℝ)|^69 ≤ (3183446643787/25000000000000 : ℝ)^53
        have hw : |(-2053542229/10000000000 : ℝ)|=(2053542229/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c308054_s4_s4_21 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-582790173/5000000000 : ℝ)*x 0 + (500524569/1000000000 : ℝ)*x 1 + (-6166699037/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (582790173/5000000000 : ℝ)^69 ≤ (3045885992871/50000000000000 : ℝ)^53 := by
    have hnat : (582790173 : ℕ)^69*50000000000000^53 ≤ 3045885992871^53*5000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      582790173 5000000000 3045885992871 50000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (500524569/1000000000 : ℝ)^69 ≤ (40614947720707/100000000000000 : ℝ)^53 := by
    have hnat : (500524569 : ℕ)^69*100000000000000^53 ≤ 40614947720707^53*1000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      500524569 1000000000 40614947720707 100000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (6166699037/10000000000 : ℝ)^69 ≤ (53293280280403/100000000000000 : ℝ)^53 := by
    have hnat : (6166699037 : ℕ)^69*100000000000000^53 ≤ 53293280280403^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6166699037 10000000000 53293280280403 100000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (69/16 : ℝ)) 69 53 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-582790173/5000000000 : ℝ), (500524569/1000000000 : ℝ), (-6166699037/10000000000 : ℝ)] ![(3045885992871/50000000000000 : ℝ), (40614947720707/100000000000000 : ℝ), (53293280280403/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-582790173/5000000000 : ℝ)|^69 ≤ (3045885992871/50000000000000 : ℝ)^53
        have hw : |(-582790173/5000000000 : ℝ)|=(582790173/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(500524569/1000000000 : ℝ)|^69 ≤ (40614947720707/100000000000000 : ℝ)^53
        have hw : |(500524569/1000000000 : ℝ)|=(500524569/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-6166699037/10000000000 : ℝ)|^69 ≤ (53293280280403/100000000000000 : ℝ)^53
        have hw : |(-6166699037/10000000000 : ℝ)|=(6166699037/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c308054_s4_s4_22 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ)) (x : Fin 3 → ℝ) :
    (6055407879/10000000000 : ℝ)*x 0 + (-2232383643/10000000000 : ℝ)*x 1 + (-1085653653/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (6055407879/10000000000 : ℝ)^69 ≤ (52044563672387/100000000000000 : ℝ)^53 := by
    have hnat : (6055407879 : ℕ)^69*100000000000000^53 ≤ 52044563672387^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6055407879 10000000000 52044563672387 100000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2232383643/10000000000 : ℝ)^69 ≤ (2839231069661/20000000000000 : ℝ)^53 := by
    have hnat : (2232383643 : ℕ)^69*20000000000000^53 ≤ 2839231069661^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2232383643 10000000000 2839231069661 20000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1085653653/2500000000 : ℝ)^69 ≤ (33759280960857/100000000000000 : ℝ)^53 := by
    have hnat : (1085653653 : ℕ)^69*100000000000000^53 ≤ 33759280960857^53*2500000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1085653653 2500000000 33759280960857 100000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (69/16 : ℝ)) 69 53 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(6055407879/10000000000 : ℝ), (-2232383643/10000000000 : ℝ), (-1085653653/2500000000 : ℝ)] ![(52044563672387/100000000000000 : ℝ), (2839231069661/20000000000000 : ℝ), (33759280960857/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(6055407879/10000000000 : ℝ)|^69 ≤ (52044563672387/100000000000000 : ℝ)^53
        have hw : |(6055407879/10000000000 : ℝ)|=(6055407879/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2232383643/10000000000 : ℝ)|^69 ≤ (2839231069661/20000000000000 : ℝ)^53
        have hw : |(-2232383643/10000000000 : ℝ)|=(2232383643/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1085653653/2500000000 : ℝ)|^69 ≤ (33759280960857/100000000000000 : ℝ)^53
        have hw : |(-1085653653/2500000000 : ℝ)|=(1085653653/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c308054_s4_s4_23 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ)) (x : Fin 3 → ℝ) :
    (2497208917/5000000000 : ℝ)*x 0 + (507548611/1000000000 : ℝ)*x 1 + (2695027893/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2497208917/5000000000 : ℝ)^69 ≤ (40500598217189/100000000000000 : ℝ)^53 := by
    have hnat : (2497208917 : ℕ)^69*100000000000000^53 ≤ 40500598217189^53*5000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2497208917 5000000000 40500598217189 100000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (507548611/1000000000 : ℝ)^69 ≤ (41358543313949/100000000000000 : ℝ)^53 := by
    have hnat : (507548611 : ℕ)^69*100000000000000^53 ≤ 41358543313949^53*1000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      507548611 1000000000 41358543313949 100000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2695027893/10000000000 : ℝ)^69 ≤ (907042922877/5000000000000 : ℝ)^53 := by
    have hnat : (2695027893 : ℕ)^69*5000000000000^53 ≤ 907042922877^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2695027893 10000000000 907042922877 5000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (69/16 : ℝ)) 69 53 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2497208917/5000000000 : ℝ), (507548611/1000000000 : ℝ), (2695027893/10000000000 : ℝ)] ![(40500598217189/100000000000000 : ℝ), (41358543313949/100000000000000 : ℝ), (907042922877/5000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2497208917/5000000000 : ℝ)|^69 ≤ (40500598217189/100000000000000 : ℝ)^53
        have hw : |(2497208917/5000000000 : ℝ)|=(2497208917/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(507548611/1000000000 : ℝ)|^69 ≤ (41358543313949/100000000000000 : ℝ)^53
        have hw : |(507548611/1000000000 : ℝ)|=(507548611/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2695027893/10000000000 : ℝ)|^69 ≤ (907042922877/5000000000000 : ℝ)^53
        have hw : |(2695027893/10000000000 : ℝ)|=(2695027893/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c308054_s4_s4_27 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ)) (x : Fin 3 → ℝ) :
    (5271836659/10000000000 : ℝ)*x 0 + (1012660457/2000000000 : ℝ)*x 1 + (-295821667/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5271836659/10000000000 : ℝ)^69 ≤ (21726808359643/50000000000000 : ℝ)^53 := by
    have hnat : (5271836659 : ℕ)^69*50000000000000^53 ≤ 21726808359643^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5271836659 10000000000 21726808359643 50000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1012660457/2000000000 : ℝ)^69 ≤ (10307334008497/25000000000000 : ℝ)^53 := by
    have hnat : (1012660457 : ℕ)^69*25000000000000^53 ≤ 10307334008497^53*2000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1012660457 2000000000 10307334008497 25000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (295821667/1250000000 : ℝ)^69 ≤ (15317047227617/100000000000000 : ℝ)^53 := by
    have hnat : (295821667 : ℕ)^69*100000000000000^53 ≤ 15317047227617^53*1250000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      295821667 1250000000 15317047227617 100000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (69/16 : ℝ)) 69 53 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5271836659/10000000000 : ℝ), (1012660457/2000000000 : ℝ), (-295821667/1250000000 : ℝ)] ![(21726808359643/50000000000000 : ℝ), (10307334008497/25000000000000 : ℝ), (15317047227617/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5271836659/10000000000 : ℝ)|^69 ≤ (21726808359643/50000000000000 : ℝ)^53
        have hw : |(5271836659/10000000000 : ℝ)|=(5271836659/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1012660457/2000000000 : ℝ)|^69 ≤ (10307334008497/25000000000000 : ℝ)^53
        have hw : |(1012660457/2000000000 : ℝ)|=(1012660457/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-295821667/1250000000 : ℝ)|^69 ≤ (15317047227617/100000000000000 : ℝ)^53
        have hw : |(-295821667/1250000000 : ℝ)|=(295821667/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_c308054_s4 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (156711/100000 : ℝ) (11517/6250 : ℝ) (3861/5000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, false]])
    (hprev3 : (0 : ℝ) ≤ ((4239/10000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(4239/10000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(44379/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(44379/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-30167/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-30167/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((6163/25000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(6163/25000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(5171/20000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(5171/20000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-8111/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-8111/50000 : ℝ)*X 1 2) := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : RawLinearData _ _ X N P T := raw_linear_data (by linarith : (1 : ℝ) ≤ p) X hX.raw
  have bounds := raw_linear_data_bounds f (by norm_num)
  have main0 : (3861/5000 : ℝ)*P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.main 0
    change (3861/5000 : ℝ)*P 0 ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order0 : 0 ≤ ((1 : ℝ)*(X 1 2+X 2 2)) ∧ ((1 : ℝ)*(X 1 2+X 2 2)) ≤ ((1 : ℝ)*(X 1 1+X 2 1)) ∧ ((1 : ℝ)*(X 1 1+X 2 1)) ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.ordered 0
    change 0 ≤ ((1 : ℝ)*pair X 0 2) ∧ ((1 : ℝ)*pair X 0 2) ≤ ((1 : ℝ)*pair X 0 1) ∧ ((1 : ℝ)*pair X 0 1) ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main1 : (3861/5000 : ℝ)*P 1 ≤ ((1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.main 1
    change (3861/5000 : ℝ)*P 1 ≤ ((1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order1 : 0 ≤ ((-1 : ℝ)*(X 0 2+X 2 2)) ∧ ((-1 : ℝ)*(X 0 2+X 2 2)) ≤ ((1 : ℝ)*(X 0 0+X 2 0)) ∧ ((1 : ℝ)*(X 0 0+X 2 0)) ≤ ((1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.ordered 1
    change 0 ≤ ((-1 : ℝ)*pair X 1 2) ∧ ((-1 : ℝ)*pair X 1 2) ≤ ((1 : ℝ)*pair X 1 0) ∧ ((1 : ℝ)*pair X 1 0) ≤ ((1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main2 : (3861/5000 : ℝ)*P 2 ≤ ((-1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.main 2
    change (3861/5000 : ℝ)*P 2 ≤ ((-1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order2 : 0 ≤ ((1 : ℝ)*(X 0 1+X 1 1)) ∧ ((1 : ℝ)*(X 0 1+X 1 1)) ≤ ((1 : ℝ)*(X 0 0+X 1 0)) ∧ ((1 : ℝ)*(X 0 0+X 1 0)) ≤ ((-1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.ordered 2
    change 0 ≤ ((1 : ℝ)*pair X 2 1) ∧ ((1 : ℝ)*pair X 2 1) ≤ ((1 : ℝ)*pair X 2 0) ∧ ((1 : ℝ)*pair X 2 0) ≤ ((-1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have base39 : ((-1 : ℝ)*X 1 2+(-1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order0.1]
  have base40 : ((-1 : ℝ)*X 1 1+(1 : ℝ)*X 1 2+(-1 : ℝ)*X 2 1+(1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order0.2.1]
  have base50 : ((-1 : ℝ)*X 0 0+(-1 : ℝ)*X 0 2+(-1 : ℝ)*X 2 0+(-1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order1.2.1]
  have base60 : ((-1 : ℝ)*X 0 0+(1 : ℝ)*X 0 1+(-1 : ℝ)*X 1 0+(1 : ℝ)*X 1 1) ≤ (0 : ℝ) := by
    linarith only [order2.2.1]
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
  rcases hprev3 with ⟨ratio_s3_0,ratio_s3_1,ratio_s3_2⟩
  have s4_pow0 : (4239/10000 : ℝ) ^ (17/4 : ℝ) ≤ (651342668482590533/25000000000000000000 : ℝ) := by
    have hpowers : (4239/10000 : ℝ)^17 ≤ (651342668482590533/25000000000000000000 : ℝ)^4 := by
      have hnat : (4239 : ℕ)^17*25000000000000000000^4 ≤ 651342668482590533^4*10000^17 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        4239 10000 651342668482590533 25000000000000000000 17 4 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (4239/10000 : ℝ)) (X := (651342668482590533/25000000000000000000 : ℝ)) (by norm_num) (by norm_num) 17 4 (by norm_num) hpowers
    exact h
  have s4_corner0a : (25651342668482590533/25000000000000000000 : ℝ) ≤ (1006070135201823/1000000000000000 : ℝ) ^ (17/4 : ℝ) := by
    have hpowers : (25651342668482590533/25000000000000000000 : ℝ)^4 ≤ (1006070135201823/1000000000000000 : ℝ)^17 := by
      have hnat : (25651342668482590533 : ℕ)^4*1000000000000000^17 ≤ 1006070135201823^17*25000000000000000000^4 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        25651342668482590533 25000000000000000000 1006070135201823 1000000000000000 4 17 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (1006070135201823/1000000000000000 : ℝ)) (X := (25651342668482590533/25000000000000000000 : ℝ)) (by norm_num) 17 4 (by norm_num) hpowers
    exact h
  have s4_corner0b : (13151342668482590533/12500000000000000000 : ℝ) ≤ (10120235231997083/10000000000000000 : ℝ) ^ (17/4 : ℝ) := by
    have hpowers : (13151342668482590533/12500000000000000000 : ℝ)^4 ≤ (10120235231997083/10000000000000000 : ℝ)^17 := by
      have hnat : (13151342668482590533 : ℕ)^4*10000000000000000^17 ≤ 10120235231997083^17*12500000000000000000^4 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        13151342668482590533 12500000000000000000 10120235231997083 10000000000000000 4 17 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10120235231997083/10000000000000000 : ℝ)) (X := (13151342668482590533/12500000000000000000 : ℝ)) (by norm_num) 17 4 (by norm_num) hpowers
    exact h
  have major_s4_0 : P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0))+(6070135201823/423900000000000 : ℝ)*((1 : ℝ)*(X 1 1+X 2 1))+(59533879978853/4239000000000000 : ℝ)*((1 : ℝ)*(X 1 2+X 2 2)) := by
    have hh := chart_majorant (a := (17/4 : ℝ)) (rho := (4239/10000 : ℝ)) (alpha := (6070135201823/423900000000000 : ℝ)) (beta := (59533879978853/4239000000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s4_pow0,s4_corner0a]) (by linarith only [s4_pow0,s4_corner0b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, false]] hX 0 (by
        change ((1 : ℝ)*pair X 0 1) ≤ (4239/10000 : ℝ)*((1 : ℝ)*pair X 0 0)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s3_0])
    change lpNorm p (pair X 0) ≤ ((1 : ℝ)*pair X 0 0)+(6070135201823/423900000000000 : ℝ)*((1 : ℝ)*pair X 0 1)+(59533879978853/4239000000000000 : ℝ)*((1 : ℝ)*pair X 0 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s4_pow1 : (44379/100000 : ℝ) ^ (17/4 : ℝ) ≤ (395744090917739749/12500000000000000000 : ℝ) := by
    have hpowers : (44379/100000 : ℝ)^17 ≤ (395744090917739749/12500000000000000000 : ℝ)^4 := by
      have hnat : (44379 : ℕ)^17*12500000000000000000^4 ≤ 395744090917739749^4*100000^17 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        44379 100000 395744090917739749 12500000000000000000 17 4 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (44379/100000 : ℝ)) (X := (395744090917739749/12500000000000000000 : ℝ)) (by norm_num) (by norm_num) 17 4 (by norm_num) hpowers
    exact h
  have s4_corner1a : (12895744090917739749/12500000000000000000 : ℝ) ≤ (402944307743497/400000000000000 : ℝ) ^ (17/4 : ℝ) := by
    have hpowers : (12895744090917739749/12500000000000000000 : ℝ)^4 ≤ (402944307743497/400000000000000 : ℝ)^17 := by
      have hnat : (12895744090917739749 : ℕ)^4*400000000000000^17 ≤ 402944307743497^17*12500000000000000000^4 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        12895744090917739749 12500000000000000000 402944307743497 400000000000000 4 17 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (402944307743497/400000000000000 : ℝ)) (X := (12895744090917739749/12500000000000000000 : ℝ)) (by norm_num) 17 4 (by norm_num) hpowers
    exact h
  have s4_corner1b : (6645744090917739749/6250000000000000000 : ℝ) ≤ (2536376940106067/2500000000000000 : ℝ) ^ (17/4 : ℝ) := by
    have hpowers : (6645744090917739749/6250000000000000000 : ℝ)^4 ≤ (2536376940106067/2500000000000000 : ℝ)^17 := by
      have hnat : (6645744090917739749 : ℕ)^4*2500000000000000^17 ≤ 2536376940106067^17*6250000000000000000^4 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        6645744090917739749 6250000000000000000 2536376940106067 2500000000000000 4 17 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2536376940106067/2500000000000000 : ℝ)) (X := (6645744090917739749/6250000000000000000 : ℝ)) (by norm_num) 17 4 (by norm_num) hpowers
    exact h
  have major_s4_1 : P 1 ≤ ((1 : ℝ)*(X 0 1+X 2 1))+(327145304833/19724000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 2 0))+(71900066836843/4437900000000000 : ℝ)*((-1 : ℝ)*(X 0 2+X 2 2)) := by
    have hh := chart_majorant (a := (17/4 : ℝ)) (rho := (44379/100000 : ℝ)) (alpha := (327145304833/19724000000000 : ℝ)) (beta := (71900066836843/4437900000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s4_pow1,s4_corner1a]) (by linarith only [s4_pow1,s4_corner1b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, false]] hX 1 (by
        change ((1 : ℝ)*pair X 1 0) ≤ (44379/100000 : ℝ)*((1 : ℝ)*pair X 1 1)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s3_1])
    change lpNorm p (pair X 1) ≤ ((1 : ℝ)*pair X 1 1)+(327145304833/19724000000000 : ℝ)*((1 : ℝ)*pair X 1 0)+(71900066836843/4437900000000000 : ℝ)*((-1 : ℝ)*pair X 1 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s4_pow2 : (30167/100000 : ℝ) ^ (17/4 : ℝ) ≤ (122755658308739847/20000000000000000000 : ℝ) := by
    have hpowers : (30167/100000 : ℝ)^17 ≤ (122755658308739847/20000000000000000000 : ℝ)^4 := by
      have hnat : (30167 : ℕ)^17*20000000000000000000^4 ≤ 122755658308739847^4*100000^17 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        30167 100000 122755658308739847 20000000000000000000 17 4 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (30167/100000 : ℝ)) (X := (122755658308739847/20000000000000000000 : ℝ)) (by norm_num) (by norm_num) 17 4 (by norm_num) hpowers
    exact h
  have s4_corner2a : (20122755658308739847/20000000000000000000 : ℝ) ≤ (400576322875903/400000000000000 : ℝ) ^ (17/4 : ℝ) := by
    have hpowers : (20122755658308739847/20000000000000000000 : ℝ)^4 ≤ (400576322875903/400000000000000 : ℝ)^17 := by
      have hnat : (20122755658308739847 : ℕ)^4*400000000000000^17 ≤ 400576322875903^17*20000000000000000000^4 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        20122755658308739847 20000000000000000000 400576322875903 400000000000000 4 17 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (400576322875903/400000000000000 : ℝ)) (X := (20122755658308739847/20000000000000000000 : ℝ)) (by norm_num) 17 4 (by norm_num) hpowers
    exact h
  have s4_corner2b : (10122755658308739847/10000000000000000000 : ℝ) ≤ (1253593635822991/1250000000000000 : ℝ) ^ (17/4 : ℝ) := by
    have hpowers : (10122755658308739847/10000000000000000000 : ℝ)^4 ≤ (1253593635822991/1250000000000000 : ℝ)^17 := by
      have hnat : (10122755658308739847 : ℕ)^4*1250000000000000^17 ≤ 1253593635822991^17*10000000000000000000^4 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        10122755658308739847 10000000000000000000 1253593635822991 1250000000000000 4 17 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (1253593635822991/1250000000000000 : ℝ)) (X := (10122755658308739847/10000000000000000000 : ℝ)) (by norm_num) 17 4 (by norm_num) hpowers
    exact h
  have major_s4_2 : P 2 ≤ ((-1 : ℝ)*(X 0 2+X 1 2))+(576322875903/120668000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 1 0))+(14341014686353/3016700000000000 : ℝ)*((1 : ℝ)*(X 0 1+X 1 1)) := by
    have hh := chart_majorant (a := (17/4 : ℝ)) (rho := (30167/100000 : ℝ)) (alpha := (576322875903/120668000000000 : ℝ)) (beta := (14341014686353/3016700000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s4_pow2,s4_corner2a]) (by linarith only [s4_pow2,s4_corner2b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, false]] hX 2 (by
        change ((1 : ℝ)*pair X 2 0) ≤ (30167/100000 : ℝ)*((-1 : ℝ)*pair X 2 2)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s3_2])
    change lpNorm p (pair X 2) ≤ ((-1 : ℝ)*pair X 2 2)+(576322875903/120668000000000 : ℝ)*((1 : ℝ)*pair X 2 0)+(14341014686353/3016700000000000 : ℝ)*((1 : ℝ)*pair X 2 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have sp_s4_0 : ((-1752392419/10000000000 : ℝ)*X 0 0+(70836867/156250000 : ℝ)*X 0 1+(-777980099/1250000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c308054_s4_s4_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_1 : ((5455343679/10000000000 : ℝ)*X 1 0+(-538157669/2000000000 : ℝ)*X 1 1+(-2303688287/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c308054_s4_s4_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_2 : ((1015751273/2000000000 : ℝ)*X 2 0+(506681807/1000000000 : ℝ)*X 2 1+(1301590467/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c308054_s4_s4_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_6 : ((5071912237/10000000000 : ℝ)*X 0 0+(2530960423/5000000000 : ℝ)*X 0 1+(-654382093/2500000000 : ℝ)*X 0 2+(5071912237/10000000000 : ℝ)*X 1 0+(2530960423/5000000000 : ℝ)*X 1 1+(-654382093/2500000000 : ℝ)*X 1 2+(5071912237/10000000000 : ℝ)*X 2 0+(2530960423/5000000000 : ℝ)*X 2 1+(-654382093/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c308054_s4_s4_6 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_7 : ((-420995381/2500000000 : ℝ)*X 0 0+(4241614629/10000000000 : ℝ)*X 0 1+(-130613197/200000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c308054_s4_s4_7 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_8 : ((1068513081/2000000000 : ℝ)*X 1 0+(-1103621031/5000000000 : ℝ)*X 1 1+(-2558406379/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c308054_s4_s4_8 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_9 : ((4919583993/10000000000 : ℝ)*X 2 0+(701290873/1250000000 : ℝ)*X 2 1+(2106999383/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c308054_s4_s4_9 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_13 : ((2508284743/5000000000 : ℝ)*X 0 0+(5605249667/10000000000 : ℝ)*X 0 1+(-1987128183/10000000000 : ℝ)*X 0 2+(2508284743/5000000000 : ℝ)*X 1 0+(5605249667/10000000000 : ℝ)*X 1 1+(-1987128183/10000000000 : ℝ)*X 1 2+(2508284743/5000000000 : ℝ)*X 2 0+(5605249667/10000000000 : ℝ)*X 2 1+(-1987128183/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c308054_s4_s4_13 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_14 : ((-1352695291/10000000000 : ℝ)*X 0 0+(4517219923/10000000000 : ℝ)*X 0 1+(-6499541719/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c308054_s4_s4_14 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_15 : ((19849059/39062500 : ℝ)*X 1 0+(-629239003/2500000000 : ℝ)*X 1 1+(-5134243817/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c308054_s4_s4_15 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_16 : ((1126518227/2000000000 : ℝ)*X 2 0+(4909878523/10000000000 : ℝ)*X 2 1+(417913961/2000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c308054_s4_s4_16 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_20 : ((5589316213/10000000000 : ℝ)*X 0 0+(2491267889/5000000000 : ℝ)*X 0 1+(-2053542229/10000000000 : ℝ)*X 0 2+(5589316213/10000000000 : ℝ)*X 1 0+(2491267889/5000000000 : ℝ)*X 1 1+(-2053542229/10000000000 : ℝ)*X 1 2+(5589316213/10000000000 : ℝ)*X 2 0+(2491267889/5000000000 : ℝ)*X 2 1+(-2053542229/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c308054_s4_s4_20 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_21 : ((-582790173/5000000000 : ℝ)*X 0 0+(500524569/1000000000 : ℝ)*X 0 1+(-6166699037/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c308054_s4_s4_21 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_22 : ((6055407879/10000000000 : ℝ)*X 1 0+(-2232383643/10000000000 : ℝ)*X 1 1+(-1085653653/2500000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c308054_s4_s4_22 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_23 : ((2497208917/5000000000 : ℝ)*X 2 0+(507548611/1000000000 : ℝ)*X 2 1+(2695027893/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c308054_s4_s4_23 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_27 : ((5271836659/10000000000 : ℝ)*X 0 0+(1012660457/2000000000 : ℝ)*X 0 1+(-295821667/1250000000 : ℝ)*X 0 2+(5271836659/10000000000 : ℝ)*X 1 0+(1012660457/2000000000 : ℝ)*X 1 1+(-295821667/1250000000 : ℝ)*X 1 2+(5271836659/10000000000 : ℝ)*X 2 0+(1012660457/2000000000 : ℝ)*X 2 1+(-295821667/1250000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c308054_s4_s4_27 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have ratio_s4_0 : (0 : ℝ) ≤ ((6163/25000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(6163/25000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (24424088206484712420972123/1859418462500000000000000000000 : ℝ) := by norm_num
    linear_combination (755461039011/500000000000 : ℝ)*(base39) + (3006481/500000000000 : ℝ)*(base50) + (323098560609/500000000000 : ℝ)*(base60) + (4654608174243/500000000000 : ℝ)*(major_s4_0) + (4654608174243/500000000000 : ℝ)*(major_s4_1) + (4654608174243/500000000000 : ℝ)*(major_s4_2) + (91465611/1000000000000 : ℝ)*(sp_s4_0) + (12677904018531/1000000000000 : ℝ)*(sp_s4_7) + (633887218679/50000000000 : ℝ)*(sp_s4_8) + (1584735738321/125000000000 : ℝ)*(sp_s4_9) + (5940371989513/1000000000000 : ℝ)*(sp_s4_13) + (30422433/500000000000 : ℝ)*(sp_s4_14) + (77988857/250000000000 : ℝ)*(sp_s4_15) + (4260561/25000000000 : ℝ)*(sp_s4_23) + (5940371989513/1000000000000 : ℝ)*(f.failure) + (12678056329007/1000000000000 : ℝ)*(f.sum) + (106550049038961717/1487534770000000000000000000000 : ℝ)*base63 + (393608350181981/1508350000000000000000000000 : ℝ)*base64 + (17972542219259/61637500000000000000000000 : ℝ)*base66 + (19731192907647/60334000000000000000000000 : ℝ)*base69 + (130123204895443559/710432850000000000000000000000 : ℝ)*base70 + (103649239029281/235500000000000000000000000 : ℝ)*base73 + (15113363098067/49310000000000000000000000 : ℝ)*base74 + (26238033689/5887500000000000000000000 : ℝ)*base77 + (24558871623458699/1161250500000000000000000000000 : ℝ)*base78 + (1/1000000000000 : ℝ)*base81 + (1/1000000000000 : ℝ)*base83 + (1/1000000000000 : ℝ)*base85 + (28257/100000000000000000 : ℝ)*base86 + (28257/100000000000000000 : ℝ)*base88 + (28257/100000000000000000 : ℝ)*base90 + hcertificate_margin
  have ratio_s4_1 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(5171/20000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(5171/20000 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (150652536840879170775078179459/11677147944500000000000000000000000 : ℝ) := by norm_num
    linear_combination (726383795873/500000000000 : ℝ)*(base39) + (2363083/250000000000 : ℝ)*(base40) + (204859324223/500000000000 : ℝ)*(base60) + (9330979019409/1000000000000 : ℝ)*(major_s4_0) + (9330979019409/1000000000000 : ℝ)*(major_s4_1) + (9330979019409/1000000000000 : ℝ)*(major_s4_2) + (12759931/500000000000 : ℝ)*(sp_s4_6) + (10978497/40000000000 : ℝ)*(sp_s4_7) + (19269831/100000000000 : ℝ)*(sp_s4_8) + (6353710074799/500000000000 : ℝ)*(sp_s4_14) + (12707501913713/1000000000000 : ℝ)*(sp_s4_15) + (1588455729971/125000000000 : ℝ)*(sp_s4_16) + (5954233606433/1000000000000 : ℝ)*(sp_s4_20) + (9754451/200000000000 : ℝ)*(sp_s4_23) + (744282390787/125000000000 : ℝ)*(f.failure) + (12707694612023/1000000000000 : ℝ)*(f.sum) + (27732301907037621/297506954000000000000000000000 : ℝ)*base63 + (1091888696719027/3016700000000000000000000000 : ℝ)*base65 + (84412409396587/493100000000000000000000000 : ℝ)*base67 + (31051433888103/120668000000000000000000000 : ℝ)*base68 + (76032879881162027/355216425000000000000000000000 : ℝ)*base71 + (315690809394853/471000000000000000000000000 : ℝ)*base73 + (6154992046959/98620000000000000000000000 : ℝ)*base75 + (21625786532777/47100000000000000000000000 : ℝ)*base76 + (776603107252246013/2322501000000000000000000000000 : ℝ)*base79 + (9057/12500000000000000 : ℝ)*base87 + (9057/12500000000000000 : ℝ)*base89 + (9057/12500000000000000 : ℝ)*base91 + (1/1000000000000 : ℝ)*base92 + hcertificate_margin
  have ratio_s4_2 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-8111/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-8111/50000 : ℝ)*X 1 2) := by
    have hcertificate_margin : (0 : ℝ) ≤ (155655626388833774735677107927/11677147944500000000000000000000000 : ℝ) := by norm_num
    linear_combination (1395824808459/1000000000000 : ℝ)*(base39) + (134897/500000000000 : ℝ)*(base40) + (1786919/250000000000 : ℝ)*(base50) + (6397761137327/1000000000000 : ℝ)*(major_s4_0) + (6397761137327/1000000000000 : ℝ)*(major_s4_1) + (6397761137327/1000000000000 : ℝ)*(major_s4_2) + (70885451/1000000000000 : ℝ)*(sp_s4_1) + (113163201/1000000000000 : ℝ)*(sp_s4_2) + (6123379/62500000000 : ℝ)*(sp_s4_13) + (173109747/500000000000 : ℝ)*(sp_s4_20) + (8712995776519/1000000000000 : ℝ)*(sp_s4_21) + (2178231222767/250000000000 : ℝ)*(sp_s4_22) + (4356441306659/500000000000 : ℝ)*(sp_s4_23) + (4082077861261/1000000000000 : ℝ)*(sp_s4_27) + (4082522054819/1000000000000 : ℝ)*(f.failure) + (8712995776519/1000000000000 : ℝ)*(f.sum) + (532486371341114957/1487534770000000000000000000000 : ℝ)*base62 + (1081700897651619/3016700000000000000000000000 : ℝ)*base64 + (155968944674569/4437900000000000000000000000 : ℝ)*base67 + (229754972194479/603340000000000000000000000 : ℝ)*base68 + (1353258941126176741/3196947825000000000000000000000 : ℝ)*base70 + (3116891388619531/4239000000000000000000000000 : ℝ)*base73 + (69746152090569/98620000000000000000000000 : ℝ)*base74 + (324407036850329/423900000000000000000000000 : ℝ)*base76 + (1512578303431035851/20902509000000000000000000000000 : ℝ)*base79 + (40309/100000000000000000 : ℝ)*base87 + (40309/100000000000000000 : ℝ)*base89 + (40309/100000000000000000 : ℝ)*base91 + hcertificate_margin
  exact ⟨ratio_s4_0,ratio_s4_1,ratio_s4_2⟩

end HlawkaSchatten.DiagonalCutoff4

theorem solution (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (156711/100000 : ℝ) (11517/6250 : ℝ) (3861/5000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, false]])
    (hprev3 : (0 : ℝ) ≤ ((4239/10000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(4239/10000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(44379/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(44379/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-30167/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-30167/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((6163/25000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(6163/25000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(5171/20000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(5171/20000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-8111/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-8111/50000 : ℝ)*X 1 2) := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c308054_s4 p hpa hpb X hX hprev3

#print axioms solution
