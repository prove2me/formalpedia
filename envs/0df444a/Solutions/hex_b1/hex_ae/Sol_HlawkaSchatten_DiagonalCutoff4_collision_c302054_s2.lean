-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c302054_s2
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T15:22:36.350991+00:00
-- url     : https://prove2.me/submissions/558413f9-1504-4fa2-b9d5-dbfa13fb9b4d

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
theorem collision_support_c302054_s2_s2_0 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ)) (x : Fin 3 → ℝ) :
    (-345728299/10000000000 : ℝ)*x 0 + (4462130971/10000000000 : ℝ)*x 1 + (-3580633723/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (345728299/10000000000 : ℝ)^33 ≤ (36811213001/3125000000000 : ℝ)^25 := by
    have hnat : (345728299 : ℕ)^33*3125000000000^25 ≤ 36811213001^25*10000000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      345728299 10000000000 36811213001 3125000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4462130971/10000000000 : ℝ)^33 ≤ (1723319721359/5000000000000 : ℝ)^25 := by
    have hnat : (4462130971 : ℕ)^33*5000000000000^25 ≤ 1723319721359^25*10000000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4462130971 10000000000 1723319721359 5000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3580633723/5000000000 : ℝ)^33 ≤ (64355646743239/100000000000000 : ℝ)^25 := by
    have hnat : (3580633723 : ℕ)^33*100000000000000^25 ≤ 64355646743239^25*5000000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3580633723 5000000000 64355646743239 100000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (33/8 : ℝ)) 33 25 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-345728299/10000000000 : ℝ), (4462130971/10000000000 : ℝ), (-3580633723/5000000000 : ℝ)] ![(36811213001/3125000000000 : ℝ), (1723319721359/5000000000000 : ℝ), (64355646743239/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-345728299/10000000000 : ℝ)|^33 ≤ (36811213001/3125000000000 : ℝ)^25
        have hw : |(-345728299/10000000000 : ℝ)|=(345728299/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4462130971/10000000000 : ℝ)|^33 ≤ (1723319721359/5000000000000 : ℝ)^25
        have hw : |(4462130971/10000000000 : ℝ)|=(4462130971/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-3580633723/5000000000 : ℝ)|^33 ≤ (64355646743239/100000000000000 : ℝ)^25
        have hw : |(-3580633723/5000000000 : ℝ)|=(3580633723/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c302054_s2_s2_1 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ)) (x : Fin 3 → ℝ) :
    (2913494041/5000000000 : ℝ)*x 0 + (-1794500099/10000000000 : ℝ)*x 1 + (-5053692709/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2913494041/5000000000 : ℝ)^33 ≤ (49021461097253/100000000000000 : ℝ)^25 := by
    have hnat : (2913494041 : ℕ)^33*100000000000000^25 ≤ 49021461097253^25*5000000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2913494041 5000000000 49021461097253 100000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1794500099/10000000000 : ℝ)^33 ≤ (1035631859573/10000000000000 : ℝ)^25 := by
    have hnat : (1794500099 : ℕ)^33*10000000000000^25 ≤ 1035631859573^25*10000000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1794500099 10000000000 1035631859573 10000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5053692709/10000000000 : ℝ)^33 ≤ (20311110143289/50000000000000 : ℝ)^25 := by
    have hnat : (5053692709 : ℕ)^33*50000000000000^25 ≤ 20311110143289^25*10000000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5053692709 10000000000 20311110143289 50000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (33/8 : ℝ)) 33 25 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2913494041/5000000000 : ℝ), (-1794500099/10000000000 : ℝ), (-5053692709/10000000000 : ℝ)] ![(49021461097253/100000000000000 : ℝ), (1035631859573/10000000000000 : ℝ), (20311110143289/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2913494041/5000000000 : ℝ)|^33 ≤ (49021461097253/100000000000000 : ℝ)^25
        have hw : |(2913494041/5000000000 : ℝ)|=(2913494041/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1794500099/10000000000 : ℝ)|^33 ≤ (1035631859573/10000000000000 : ℝ)^25
        have hw : |(-1794500099/10000000000 : ℝ)|=(1794500099/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-5053692709/10000000000 : ℝ)|^33 ≤ (20311110143289/50000000000000 : ℝ)^25
        have hw : |(-5053692709/10000000000 : ℝ)|=(5053692709/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c302054_s2_s2_2 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ)) (x : Fin 3 → ℝ) :
    (560951143/1000000000 : ℝ)*x 0 + (2773867197/5000000000 : ℝ)*x 1 + (55841137/400000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (560951143/1000000000 : ℝ)^33 ≤ (1165523562873/2500000000000 : ℝ)^25 := by
    have hnat : (560951143 : ℕ)^33*2500000000000^25 ≤ 1165523562873^25*1000000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      560951143 1000000000 1165523562873 2500000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2773867197/5000000000 : ℝ)^33 ≤ (45944409246593/100000000000000 : ℝ)^25 := by
    have hnat : (2773867197 : ℕ)^33*100000000000000^25 ≤ 45944409246593^25*5000000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2773867197 5000000000 45944409246593 100000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (55841137/400000000 : ℝ)^33 ≤ (3717324115431/50000000000000 : ℝ)^25 := by
    have hnat : (55841137 : ℕ)^33*50000000000000^25 ≤ 3717324115431^25*400000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      55841137 400000000 3717324115431 50000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (33/8 : ℝ)) 33 25 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(560951143/1000000000 : ℝ), (2773867197/5000000000 : ℝ), (55841137/400000000 : ℝ)] ![(1165523562873/2500000000000 : ℝ), (45944409246593/100000000000000 : ℝ), (3717324115431/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(560951143/1000000000 : ℝ)|^33 ≤ (1165523562873/2500000000000 : ℝ)^25
        have hw : |(560951143/1000000000 : ℝ)|=(560951143/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2773867197/5000000000 : ℝ)|^33 ≤ (45944409246593/100000000000000 : ℝ)^25
        have hw : |(2773867197/5000000000 : ℝ)|=(2773867197/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(55841137/400000000 : ℝ)|^33 ≤ (3717324115431/50000000000000 : ℝ)^25
        have hw : |(55841137/400000000 : ℝ)|=(55841137/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c302054_s2_s2_6 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ)) (x : Fin 3 → ℝ) :
    (1098921511/2000000000 : ℝ)*x 0 + (5448880909/10000000000 : ℝ)*x 1 + (-858404263/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1098921511/2000000000 : ℝ)^33 ≤ (22682265026733/50000000000000 : ℝ)^25 := by
    have hnat : (1098921511 : ℕ)^33*50000000000000^25 ≤ 22682265026733^25*2000000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1098921511 2000000000 22682265026733 50000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5448880909/10000000000 : ℝ)^33 ≤ (44866857997353/100000000000000 : ℝ)^25 := by
    have hnat : (5448880909 : ℕ)^33*100000000000000^25 ≤ 44866857997353^25*10000000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5448880909 10000000000 44866857997353 100000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (858404263/5000000000 : ℝ)^33 ≤ (9768611930029/100000000000000 : ℝ)^25 := by
    have hnat : (858404263 : ℕ)^33*100000000000000^25 ≤ 9768611930029^25*5000000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      858404263 5000000000 9768611930029 100000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (33/8 : ℝ)) 33 25 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1098921511/2000000000 : ℝ), (5448880909/10000000000 : ℝ), (-858404263/5000000000 : ℝ)] ![(22682265026733/50000000000000 : ℝ), (44866857997353/100000000000000 : ℝ), (9768611930029/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1098921511/2000000000 : ℝ)|^33 ≤ (22682265026733/50000000000000 : ℝ)^25
        have hw : |(1098921511/2000000000 : ℝ)|=(1098921511/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5448880909/10000000000 : ℝ)|^33 ≤ (44866857997353/100000000000000 : ℝ)^25
        have hw : |(5448880909/10000000000 : ℝ)|=(5448880909/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-858404263/5000000000 : ℝ)|^33 ≤ (9768611930029/100000000000000 : ℝ)^25
        have hw : |(-858404263/5000000000 : ℝ)|=(858404263/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c302054_s2_s2_7 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ)) (x : Fin 3 → ℝ) :
    (-7256199/625000000 : ℝ)*x 0 + (506898427/2500000000 : ℝ)*x 1 + (-9042040847/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (7256199/625000000 : ℝ)^33 ≤ (55796183839/20000000000000 : ℝ)^25 := by
    have hnat : (7256199 : ℕ)^33*20000000000000^25 ≤ 55796183839^25*625000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      7256199 625000000 55796183839 20000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (506898427/2500000000 : ℝ)^33 ≤ (95061544107/781250000000 : ℝ)^25 := by
    have hnat : (506898427 : ℕ)^33*781250000000^25 ≤ 95061544107^25*2500000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      506898427 2500000000 95061544107 781250000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (9042040847/10000000000 : ℝ)^33 ≤ (87553141426343/100000000000000 : ℝ)^25 := by
    have hnat : (9042040847 : ℕ)^33*100000000000000^25 ≤ 87553141426343^25*10000000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      9042040847 10000000000 87553141426343 100000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (33/8 : ℝ)) 33 25 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-7256199/625000000 : ℝ), (506898427/2500000000 : ℝ), (-9042040847/10000000000 : ℝ)] ![(55796183839/20000000000000 : ℝ), (95061544107/781250000000 : ℝ), (87553141426343/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-7256199/625000000 : ℝ)|^33 ≤ (55796183839/20000000000000 : ℝ)^25
        have hw : |(-7256199/625000000 : ℝ)|=(7256199/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(506898427/2500000000 : ℝ)|^33 ≤ (95061544107/781250000000 : ℝ)^25
        have hw : |(506898427/2500000000 : ℝ)|=(506898427/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-9042040847/10000000000 : ℝ)|^33 ≤ (87553141426343/100000000000000 : ℝ)^25
        have hw : |(-9042040847/10000000000 : ℝ)|=(9042040847/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c302054_s2_s2_8 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ)) (x : Fin 3 → ℝ) :
    (12343343/31250000 : ℝ)*x 0 + (-134533349/1250000000 : ℝ)*x 1 + (-7247799627/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (12343343/31250000 : ℝ)^33 ≤ (366774621021/1250000000000 : ℝ)^25 := by
    have hnat : (12343343 : ℕ)^33*1250000000000^25 ≤ 366774621021^25*31250000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      12343343 31250000 366774621021 1250000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (134533349/1250000000 : ℝ)^33 ≤ (2636964758137/50000000000000 : ℝ)^25 := by
    have hnat : (134533349 : ℕ)^33*50000000000000^25 ≤ 2636964758137^25*1250000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      134533349 1250000000 2636964758137 50000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (7247799627/10000000000 : ℝ)^33 ≤ (3269205039423/5000000000000 : ℝ)^25 := by
    have hnat : (7247799627 : ℕ)^33*5000000000000^25 ≤ 3269205039423^25*10000000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      7247799627 10000000000 3269205039423 5000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (33/8 : ℝ)) 33 25 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(12343343/31250000 : ℝ), (-134533349/1250000000 : ℝ), (-7247799627/10000000000 : ℝ)] ![(366774621021/1250000000000 : ℝ), (2636964758137/50000000000000 : ℝ), (3269205039423/5000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(12343343/31250000 : ℝ)|^33 ≤ (366774621021/1250000000000 : ℝ)^25
        have hw : |(12343343/31250000 : ℝ)|=(12343343/31250000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-134533349/1250000000 : ℝ)|^33 ≤ (2636964758137/50000000000000 : ℝ)^25
        have hw : |(-134533349/1250000000 : ℝ)|=(134533349/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-7247799627/10000000000 : ℝ)|^33 ≤ (3269205039423/5000000000000 : ℝ)^25
        have hw : |(-7247799627/10000000000 : ℝ)|=(7247799627/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c302054_s2_s2_9 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ)) (x : Fin 3 → ℝ) :
    (868180317/2500000000 : ℝ)*x 0 + (990006197/1250000000 : ℝ)*x 1 + (116055553/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (868180317/2500000000 : ℝ)^33 ≤ (12378109142833/50000000000000 : ℝ)^25 := by
    have hnat : (868180317 : ℕ)^33*50000000000000^25 ≤ 12378109142833^25*2500000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      868180317 2500000000 12378109142833 50000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (990006197/1250000000 : ℝ)^33 ≤ (73505667902659/100000000000000 : ℝ)^25 := by
    have hnat : (990006197 : ℕ)^33*100000000000000^25 ≤ 73505667902659^25*1250000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      990006197 1250000000 73505667902659 100000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (116055553/2500000000 : ℝ)^33 ≤ (869056904487/50000000000000 : ℝ)^25 := by
    have hnat : (116055553 : ℕ)^33*50000000000000^25 ≤ 869056904487^25*2500000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      116055553 2500000000 869056904487 50000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (33/8 : ℝ)) 33 25 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(868180317/2500000000 : ℝ), (990006197/1250000000 : ℝ), (116055553/2500000000 : ℝ)] ![(12378109142833/50000000000000 : ℝ), (73505667902659/100000000000000 : ℝ), (869056904487/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(868180317/2500000000 : ℝ)|^33 ≤ (12378109142833/50000000000000 : ℝ)^25
        have hw : |(868180317/2500000000 : ℝ)|=(868180317/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(990006197/1250000000 : ℝ)|^33 ≤ (73505667902659/100000000000000 : ℝ)^25
        have hw : |(990006197/1250000000 : ℝ)|=(990006197/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(116055553/2500000000 : ℝ)|^33 ≤ (869056904487/50000000000000 : ℝ)^25
        have hw : |(116055553/2500000000 : ℝ)|=(116055553/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c302054_s2_s2_13 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ)) (x : Fin 3 → ℝ) :
    (3778484811/10000000000 : ℝ)*x 0 + (3805434543/5000000000 : ℝ)*x 1 + (-313536221/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (3778484811/10000000000 : ℝ)^33 ≤ (27673197244501/100000000000000 : ℝ)^25 := by
    have hnat : (3778484811 : ℕ)^33*100000000000000^25 ≤ 27673197244501^25*10000000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3778484811 10000000000 27673197244501 100000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3805434543/5000000000 : ℝ)^33 ≤ (69741809666097/100000000000000 : ℝ)^25 := by
    have hnat : (3805434543 : ℕ)^33*100000000000000^25 ≤ 69741809666097^25*5000000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3805434543 5000000000 69741809666097 100000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (313536221/5000000000 : ℝ)^33 ≤ (2584993075619/100000000000000 : ℝ)^25 := by
    have hnat : (313536221 : ℕ)^33*100000000000000^25 ≤ 2584993075619^25*5000000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      313536221 5000000000 2584993075619 100000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (33/8 : ℝ)) 33 25 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(3778484811/10000000000 : ℝ), (3805434543/5000000000 : ℝ), (-313536221/5000000000 : ℝ)] ![(27673197244501/100000000000000 : ℝ), (69741809666097/100000000000000 : ℝ), (2584993075619/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(3778484811/10000000000 : ℝ)|^33 ≤ (27673197244501/100000000000000 : ℝ)^25
        have hw : |(3778484811/10000000000 : ℝ)|=(3778484811/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3805434543/5000000000 : ℝ)|^33 ≤ (69741809666097/100000000000000 : ℝ)^25
        have hw : |(3805434543/5000000000 : ℝ)|=(3805434543/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-313536221/5000000000 : ℝ)|^33 ≤ (2584993075619/100000000000000 : ℝ)^25
        have hw : |(-313536221/5000000000 : ℝ)|=(313536221/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c302054_s2_s2_14 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ)) (x : Fin 3 → ℝ) :
    (1868891/10000000000 : ℝ)*x 0 + (2223506043/10000000000 : ℝ)*x 1 + (-8940333013/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1868891/10000000000 : ℝ)^33 ≤ (149761733/12500000000000 : ℝ)^25 := by
    have hnat : (1868891 : ℕ)^33*12500000000000^25 ≤ 149761733^25*10000000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1868891 10000000000 149761733 12500000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2223506043/10000000000 : ℝ)^33 ≤ (3435821423169/25000000000000 : ℝ)^25 := by
    have hnat : (2223506043 : ℕ)^33*25000000000000^25 ≤ 3435821423169^25*10000000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2223506043 10000000000 3435821423169 25000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (8940333013/10000000000 : ℝ)^33 ≤ (86255516194933/100000000000000 : ℝ)^25 := by
    have hnat : (8940333013 : ℕ)^33*100000000000000^25 ≤ 86255516194933^25*10000000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      8940333013 10000000000 86255516194933 100000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (33/8 : ℝ)) 33 25 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1868891/10000000000 : ℝ), (2223506043/10000000000 : ℝ), (-8940333013/10000000000 : ℝ)] ![(149761733/12500000000000 : ℝ), (3435821423169/25000000000000 : ℝ), (86255516194933/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1868891/10000000000 : ℝ)|^33 ≤ (149761733/12500000000000 : ℝ)^25
        have hw : |(1868891/10000000000 : ℝ)|=(1868891/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2223506043/10000000000 : ℝ)|^33 ≤ (3435821423169/25000000000000 : ℝ)^25
        have hw : |(2223506043/10000000000 : ℝ)|=(2223506043/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-8940333013/10000000000 : ℝ)|^33 ≤ (86255516194933/100000000000000 : ℝ)^25
        have hw : |(-8940333013/10000000000 : ℝ)|=(8940333013/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c302054_s2_s2_15 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ)) (x : Fin 3 → ℝ) :
    (134797193/400000000 : ℝ)*x 0 + (-2140910673/10000000000 : ℝ)*x 1 + (-1411591533/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (134797193/400000000 : ℝ)^33 ≤ (23793565775661/100000000000000 : ℝ)^25 := by
    have hnat : (134797193 : ℕ)^33*100000000000000^25 ≤ 23793565775661^25*400000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      134797193 400000000 23793565775661 100000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2140910673/10000000000 : ℝ)^33 ≤ (81709038439/625000000000 : ℝ)^25 := by
    have hnat : (2140910673 : ℕ)^33*625000000000^25 ≤ 81709038439^25*10000000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2140910673 10000000000 81709038439 625000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1411591533/2000000000 : ℝ)^33 ≤ (31566494025683/50000000000000 : ℝ)^25 := by
    have hnat : (1411591533 : ℕ)^33*50000000000000^25 ≤ 31566494025683^25*2000000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1411591533 2000000000 31566494025683 50000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (33/8 : ℝ)) 33 25 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(134797193/400000000 : ℝ), (-2140910673/10000000000 : ℝ), (-1411591533/2000000000 : ℝ)] ![(23793565775661/100000000000000 : ℝ), (81709038439/625000000000 : ℝ), (31566494025683/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(134797193/400000000 : ℝ)|^33 ≤ (23793565775661/100000000000000 : ℝ)^25
        have hw : |(134797193/400000000 : ℝ)|=(134797193/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2140910673/10000000000 : ℝ)|^33 ≤ (81709038439/625000000000 : ℝ)^25
        have hw : |(-2140910673/10000000000 : ℝ)|=(2140910673/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1411591533/2000000000 : ℝ)|^33 ≤ (31566494025683/50000000000000 : ℝ)^25
        have hw : |(-1411591533/2000000000 : ℝ)|=(1411591533/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c302054_s2_s2_16 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ)) (x : Fin 3 → ℝ) :
    (983802587/1250000000 : ℝ)*x 0 + (3187321897/10000000000 : ℝ)*x 1 + (206575559/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (983802587/1250000000 : ℝ)^33 ≤ (72898281490669/100000000000000 : ℝ)^25 := by
    have hnat : (983802587 : ℕ)^33*100000000000000^25 ≤ 72898281490669^25*1250000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      983802587 1250000000 72898281490669 100000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3187321897/10000000000 : ℝ)^33 ≤ (22106613727027/100000000000000 : ℝ)^25 := by
    have hnat : (3187321897 : ℕ)^33*100000000000000^25 ≤ 22106613727027^25*10000000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3187321897 10000000000 22106613727027 100000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (206575559/2000000000 : ℝ)^33 ≤ (4995104773591/100000000000000 : ℝ)^25 := by
    have hnat : (206575559 : ℕ)^33*100000000000000^25 ≤ 4995104773591^25*2000000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      206575559 2000000000 4995104773591 100000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (33/8 : ℝ)) 33 25 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(983802587/1250000000 : ℝ), (3187321897/10000000000 : ℝ), (206575559/2000000000 : ℝ)] ![(72898281490669/100000000000000 : ℝ), (22106613727027/100000000000000 : ℝ), (4995104773591/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(983802587/1250000000 : ℝ)|^33 ≤ (72898281490669/100000000000000 : ℝ)^25
        have hw : |(983802587/1250000000 : ℝ)|=(983802587/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3187321897/10000000000 : ℝ)|^33 ≤ (22106613727027/100000000000000 : ℝ)^25
        have hw : |(3187321897/10000000000 : ℝ)|=(3187321897/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(206575559/2000000000 : ℝ)|^33 ≤ (4995104773591/100000000000000 : ℝ)^25
        have hw : |(206575559/2000000000 : ℝ)|=(206575559/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c302054_s2_s2_20 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ)) (x : Fin 3 → ℝ) :
    (7309709367/10000000000 : ℝ)*x 0 + (1911122507/5000000000 : ℝ)*x 1 + (-28843163/250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (7309709367/10000000000 : ℝ)^33 ≤ (66122329427507/100000000000000 : ℝ)^25 := by
    have hnat : (7309709367 : ℕ)^33*100000000000000^25 ≤ 66122329427507^25*10000000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      7309709367 10000000000 66122329427507 100000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1911122507/5000000000 : ℝ)^33 ≤ (702425806489/2500000000000 : ℝ)^25 := by
    have hnat : (1911122507 : ℕ)^33*2500000000000^25 ≤ 702425806489^25*5000000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1911122507 5000000000 702425806489 2500000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (28843163/250000000 : ℝ)^33 ≤ (2890319148593/50000000000000 : ℝ)^25 := by
    have hnat : (28843163 : ℕ)^33*50000000000000^25 ≤ 2890319148593^25*250000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      28843163 250000000 2890319148593 50000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (33/8 : ℝ)) 33 25 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(7309709367/10000000000 : ℝ), (1911122507/5000000000 : ℝ), (-28843163/250000000 : ℝ)] ![(66122329427507/100000000000000 : ℝ), (702425806489/2500000000000 : ℝ), (2890319148593/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(7309709367/10000000000 : ℝ)|^33 ≤ (66122329427507/100000000000000 : ℝ)^25
        have hw : |(7309709367/10000000000 : ℝ)|=(7309709367/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1911122507/5000000000 : ℝ)|^33 ≤ (702425806489/2500000000000 : ℝ)^25
        have hw : |(1911122507/5000000000 : ℝ)|=(1911122507/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-28843163/250000000 : ℝ)|^33 ≤ (2890319148593/50000000000000 : ℝ)^25
        have hw : |(-28843163/250000000 : ℝ)|=(28843163/250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c302054_s2_s2_21 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ)) (x : Fin 3 → ℝ) :
    (27640893/10000000000 : ℝ)*x 0 + (3112357499/5000000000 : ℝ)*x 1 + (-223838413/400000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (27640893/10000000000 : ℝ)^33 ≤ (41961280437/100000000000000 : ℝ)^25 := by
    have hnat : (27640893 : ℕ)^33*100000000000000^25 ≤ 41961280437^25*10000000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      27640893 10000000000 41961280437 100000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3112357499/5000000000 : ℝ)^33 ≤ (53485702307501/100000000000000 : ℝ)^25 := by
    have hnat : (3112357499 : ℕ)^33*100000000000000^25 ≤ 53485702307501^25*5000000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3112357499 5000000000 53485702307501 100000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (223838413/400000000 : ℝ)^33 ≤ (23236168202383/50000000000000 : ℝ)^25 := by
    have hnat : (223838413 : ℕ)^33*50000000000000^25 ≤ 23236168202383^25*400000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      223838413 400000000 23236168202383 50000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (33/8 : ℝ)) 33 25 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(27640893/10000000000 : ℝ), (3112357499/5000000000 : ℝ), (-223838413/400000000 : ℝ)] ![(41961280437/100000000000000 : ℝ), (53485702307501/100000000000000 : ℝ), (23236168202383/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(27640893/10000000000 : ℝ)|^33 ≤ (41961280437/100000000000000 : ℝ)^25
        have hw : |(27640893/10000000000 : ℝ)|=(27640893/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3112357499/5000000000 : ℝ)|^33 ≤ (53485702307501/100000000000000 : ℝ)^25
        have hw : |(3112357499/5000000000 : ℝ)|=(3112357499/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-223838413/400000000 : ℝ)|^33 ≤ (23236168202383/50000000000000 : ℝ)^25
        have hw : |(-223838413/400000000 : ℝ)|=(223838413/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c302054_s2_s2_22 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ)) (x : Fin 3 → ℝ) :
    (3927277327/5000000000 : ℝ)*x 0 + (-68343959/400000000 : ℝ)*x 1 + (-670110231/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (3927277327/5000000000 : ℝ)^33 ≤ (72704361890239/100000000000000 : ℝ)^25 := by
    have hnat : (3927277327 : ℕ)^33*100000000000000^25 ≤ 72704361890239^25*5000000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3927277327 5000000000 72704361890239 100000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (68343959/400000000 : ℝ)^33 ≤ (9706999042113/100000000000000 : ℝ)^25 := by
    have hnat : (68343959 : ℕ)^33*100000000000000^25 ≤ 9706999042113^25*400000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      68343959 400000000 9706999042113 100000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (670110231/2500000000 : ℝ)^33 ≤ (8794319530051/50000000000000 : ℝ)^25 := by
    have hnat : (670110231 : ℕ)^33*50000000000000^25 ≤ 8794319530051^25*2500000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      670110231 2500000000 8794319530051 50000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (33/8 : ℝ)) 33 25 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(3927277327/5000000000 : ℝ), (-68343959/400000000 : ℝ), (-670110231/2500000000 : ℝ)] ![(72704361890239/100000000000000 : ℝ), (9706999042113/100000000000000 : ℝ), (8794319530051/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(3927277327/5000000000 : ℝ)|^33 ≤ (72704361890239/100000000000000 : ℝ)^25
        have hw : |(3927277327/5000000000 : ℝ)|=(3927277327/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-68343959/400000000 : ℝ)|^33 ≤ (9706999042113/100000000000000 : ℝ)^25
        have hw : |(-68343959/400000000 : ℝ)|=(68343959/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-670110231/2500000000 : ℝ)|^33 ≤ (8794319530051/50000000000000 : ℝ)^25
        have hw : |(-670110231/2500000000 : ℝ)|=(670110231/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c302054_s2_s2_23 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ)) (x : Fin 3 → ℝ) :
    (1749023967/5000000000 : ℝ)*x 0 + (6782396993/10000000000 : ℝ)*x 1 + (2388518871/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1749023967/5000000000 : ℝ)^33 ≤ (24994819128227/100000000000000 : ℝ)^25 := by
    have hnat : (1749023967 : ℕ)^33*100000000000000^25 ≤ 24994819128227^25*5000000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1749023967 5000000000 24994819128227 100000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (6782396993/10000000000 : ℝ)^33 ≤ (59899863513297/100000000000000 : ℝ)^25 := by
    have hnat : (6782396993 : ℕ)^33*100000000000000^25 ≤ 59899863513297^25*10000000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6782396993 10000000000 59899863513297 100000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2388518871/10000000000 : ℝ)^33 ≤ (1888164667011/12500000000000 : ℝ)^25 := by
    have hnat : (2388518871 : ℕ)^33*12500000000000^25 ≤ 1888164667011^25*10000000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2388518871 10000000000 1888164667011 12500000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (33/8 : ℝ)) 33 25 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1749023967/5000000000 : ℝ), (6782396993/10000000000 : ℝ), (2388518871/10000000000 : ℝ)] ![(24994819128227/100000000000000 : ℝ), (59899863513297/100000000000000 : ℝ), (1888164667011/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1749023967/5000000000 : ℝ)|^33 ≤ (24994819128227/100000000000000 : ℝ)^25
        have hw : |(1749023967/5000000000 : ℝ)|=(1749023967/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(6782396993/10000000000 : ℝ)|^33 ≤ (59899863513297/100000000000000 : ℝ)^25
        have hw : |(6782396993/10000000000 : ℝ)|=(6782396993/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2388518871/10000000000 : ℝ)|^33 ≤ (1888164667011/12500000000000 : ℝ)^25
        have hw : |(2388518871/10000000000 : ℝ)|=(2388518871/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c302054_s2_s2_27 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ)) (x : Fin 3 → ℝ) :
    (3606350263/5000000000 : ℝ)*x 0 + (3712598761/10000000000 : ℝ)*x 1 + (-36877619/250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (3606350263/5000000000 : ℝ)^33 ≤ (32483231929859/50000000000000 : ℝ)^25 := by
    have hnat : (3606350263 : ℕ)^33*50000000000000^25 ≤ 32483231929859^25*5000000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3606350263 5000000000 32483231929859 50000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3712598761/10000000000 : ℝ)^33 ≤ (13519012968769/50000000000000 : ℝ)^25 := by
    have hnat : (3712598761 : ℕ)^33*50000000000000^25 ≤ 13519012968769^25*10000000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3712598761 10000000000 13519012968769 50000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (36877619/250000000 : ℝ)^33 ≤ (3997755094483/50000000000000 : ℝ)^25 := by
    have hnat : (36877619 : ℕ)^33*50000000000000^25 ≤ 3997755094483^25*250000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      36877619 250000000 3997755094483 50000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (33/8 : ℝ)) 33 25 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(3606350263/5000000000 : ℝ), (3712598761/10000000000 : ℝ), (-36877619/250000000 : ℝ)] ![(32483231929859/50000000000000 : ℝ), (13519012968769/50000000000000 : ℝ), (3997755094483/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(3606350263/5000000000 : ℝ)|^33 ≤ (32483231929859/50000000000000 : ℝ)^25
        have hw : |(3606350263/5000000000 : ℝ)|=(3606350263/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3712598761/10000000000 : ℝ)|^33 ≤ (13519012968769/50000000000000 : ℝ)^25
        have hw : |(3712598761/10000000000 : ℝ)|=(3712598761/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-36877619/250000000 : ℝ)|^33 ≤ (3997755094483/50000000000000 : ℝ)^25
        have hw : |(-36877619/250000000 : ℝ)|=(36877619/250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_c302054_s2 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (14917/10000 : ℝ) (36753/20000 : ℝ) (4769/6250 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, false]])
    (hprev1 : (0 : ℝ) ≤ ((43367/50000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(43367/50000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(44881/50000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(44881/50000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-73149/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-73149/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((75729/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(75729/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(39817/50000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(39817/50000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-63459/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-63459/100000 : ℝ)*X 1 2) := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : RawLinearData _ _ X N P T := raw_linear_data (by linarith : (1 : ℝ) ≤ p) X hX.raw
  have bounds := raw_linear_data_bounds f (by norm_num)
  have main0 : (4769/6250 : ℝ)*P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.main 0
    change (4769/6250 : ℝ)*P 0 ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order0 : 0 ≤ ((1 : ℝ)*(X 1 2+X 2 2)) ∧ ((1 : ℝ)*(X 1 2+X 2 2)) ≤ ((1 : ℝ)*(X 1 1+X 2 1)) ∧ ((1 : ℝ)*(X 1 1+X 2 1)) ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.ordered 0
    change 0 ≤ ((1 : ℝ)*pair X 0 2) ∧ ((1 : ℝ)*pair X 0 2) ≤ ((1 : ℝ)*pair X 0 1) ∧ ((1 : ℝ)*pair X 0 1) ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main1 : (4769/6250 : ℝ)*P 1 ≤ ((1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.main 1
    change (4769/6250 : ℝ)*P 1 ≤ ((1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order1 : 0 ≤ ((-1 : ℝ)*(X 0 2+X 2 2)) ∧ ((-1 : ℝ)*(X 0 2+X 2 2)) ≤ ((1 : ℝ)*(X 0 0+X 2 0)) ∧ ((1 : ℝ)*(X 0 0+X 2 0)) ≤ ((1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.ordered 1
    change 0 ≤ ((-1 : ℝ)*pair X 1 2) ∧ ((-1 : ℝ)*pair X 1 2) ≤ ((1 : ℝ)*pair X 1 0) ∧ ((1 : ℝ)*pair X 1 0) ≤ ((1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main2 : (4769/6250 : ℝ)*P 2 ≤ ((-1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.main 2
    change (4769/6250 : ℝ)*P 2 ≤ ((-1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order2 : 0 ≤ ((1 : ℝ)*(X 0 1+X 1 1)) ∧ ((1 : ℝ)*(X 0 1+X 1 1)) ≤ ((1 : ℝ)*(X 0 0+X 1 0)) ∧ ((1 : ℝ)*(X 0 0+X 1 0)) ≤ ((-1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.ordered 2
    change 0 ≤ ((1 : ℝ)*pair X 2 1) ∧ ((1 : ℝ)*pair X 2 1) ≤ ((1 : ℝ)*pair X 2 0) ∧ ((1 : ℝ)*pair X 2 0) ≤ ((-1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have base7 : ((1 : ℝ)*T) ≤ (36753/20000 : ℝ) := by
    linarith only [f.Tcap]
  have base39 : ((-1 : ℝ)*X 1 2+(-1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order0.1]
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
  rcases hprev1 with ⟨ratio_s1_0,ratio_s1_1,ratio_s1_2⟩
  have s2_pow0 : (43367/50000 : ℝ) ^ (65/16 : ℝ) ≤ (56091149280761145403/100000000000000000000 : ℝ) := by
    have hpowers : (43367/50000 : ℝ)^65 ≤ (56091149280761145403/100000000000000000000 : ℝ)^16 := by
      have hnat : (43367 : ℕ)^65*100000000000000000000^16 ≤ 56091149280761145403^16*50000^65 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        43367 50000 56091149280761145403 100000000000000000000 65 16 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (43367/50000 : ℝ)) (X := (56091149280761145403/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 65 16 (by norm_num) hpowers
    exact h
  have s2_corner0a : (156091149280761145403/100000000000000000000 : ℝ) ≤ (5579185628122189/5000000000000000 : ℝ) ^ (65/16 : ℝ) := by
    have hpowers : (156091149280761145403/100000000000000000000 : ℝ)^16 ≤ (5579185628122189/5000000000000000 : ℝ)^65 := by
      have hnat : (156091149280761145403 : ℕ)^16*5000000000000000^65 ≤ 5579185628122189^65*100000000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        156091149280761145403 100000000000000000000 5579185628122189 5000000000000000 16 65 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5579185628122189/5000000000000000 : ℝ)) (X := (156091149280761145403/100000000000000000000 : ℝ)) (by norm_num) 65 16 (by norm_num) hpowers
    exact h
  have s2_corner0b : (106091149280761145403/50000000000000000000 : ℝ) ≤ (3008574169310027/2500000000000000 : ℝ) ^ (65/16 : ℝ) := by
    have hpowers : (106091149280761145403/50000000000000000000 : ℝ)^16 ≤ (3008574169310027/2500000000000000 : ℝ)^65 := by
      have hnat : (106091149280761145403 : ℕ)^16*2500000000000000^65 ≤ 3008574169310027^65*50000000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        106091149280761145403 50000000000000000000 3008574169310027 2500000000000000 16 65 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (3008574169310027/2500000000000000 : ℝ)) (X := (106091149280761145403/50000000000000000000 : ℝ)) (by norm_num) 65 16 (by norm_num) hpowers
    exact h
  have major_s2_0 : P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0))+(34069742830717/255100000000000 : ℝ)*((1 : ℝ)*(X 1 1+X 2 1))+(87592542099573/867340000000000 : ℝ)*((1 : ℝ)*(X 1 2+X 2 2)) := by
    have hh := chart_majorant (a := (65/16 : ℝ)) (rho := (43367/50000 : ℝ)) (alpha := (34069742830717/255100000000000 : ℝ)) (beta := (87592542099573/867340000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s2_pow0,s2_corner0a]) (by linarith only [s2_pow0,s2_corner0b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, false]] hX 0 (by
        change ((1 : ℝ)*pair X 0 1) ≤ (43367/50000 : ℝ)*((1 : ℝ)*pair X 0 0)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s1_0])
    change lpNorm p (pair X 0) ≤ ((1 : ℝ)*pair X 0 0)+(34069742830717/255100000000000 : ℝ)*((1 : ℝ)*pair X 0 1)+(87592542099573/867340000000000 : ℝ)*((1 : ℝ)*pair X 0 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s2_pow1 : (44881/50000 : ℝ) ^ (65/16 : ℝ) ≤ (64481980054857100277/100000000000000000000 : ℝ) := by
    have hpowers : (44881/50000 : ℝ)^65 ≤ (64481980054857100277/100000000000000000000 : ℝ)^16 := by
      have hnat : (44881 : ℕ)^65*100000000000000000000^16 ≤ 64481980054857100277^16*50000^65 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        44881 50000 64481980054857100277 100000000000000000000 65 16 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (44881/50000 : ℝ)) (X := (64481980054857100277/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 65 16 (by norm_num) hpowers
    exact h
  have s2_corner1a : (164481980054857100277/100000000000000000000 : ℝ) ≤ (88305628802683/78125000000000 : ℝ) ^ (65/16 : ℝ) := by
    have hpowers : (164481980054857100277/100000000000000000000 : ℝ)^16 ≤ (88305628802683/78125000000000 : ℝ)^65 := by
      have hnat : (164481980054857100277 : ℕ)^16*78125000000000^65 ≤ 88305628802683^65*100000000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        164481980054857100277 100000000000000000000 88305628802683 78125000000000 16 65 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (88305628802683/78125000000000 : ℝ)) (X := (164481980054857100277/100000000000000000000 : ℝ)) (by norm_num) 65 16 (by norm_num) hpowers
    exact h
  have s2_corner1b : (114481980054857100277/50000000000000000000 : ℝ) ≤ (6130954126089869/5000000000000000 : ℝ) ^ (65/16 : ℝ) := by
    have hpowers : (114481980054857100277/50000000000000000000 : ℝ)^16 ≤ (6130954126089869/5000000000000000 : ℝ)^65 := by
      have hnat : (114481980054857100277 : ℕ)^16*5000000000000000^65 ≤ 6130954126089869^65*50000000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        114481980054857100277 50000000000000000000 6130954126089869 5000000000000000 16 65 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (6130954126089869/5000000000000000 : ℝ)) (X := (114481980054857100277/50000000000000000000 : ℝ)) (by norm_num) 65 16 (by norm_num) hpowers
    exact h
  have major_s2_1 : P 1 ≤ ((1 : ℝ)*(X 0 1+X 2 1))+(10180628802683/70126562500000 : ℝ)*((1 : ℝ)*(X 0 0+X 2 0))+(479393882718157/4488100000000000 : ℝ)*((-1 : ℝ)*(X 0 2+X 2 2)) := by
    have hh := chart_majorant (a := (65/16 : ℝ)) (rho := (44881/50000 : ℝ)) (alpha := (10180628802683/70126562500000 : ℝ)) (beta := (479393882718157/4488100000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s2_pow1,s2_corner1a]) (by linarith only [s2_pow1,s2_corner1b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, false]] hX 1 (by
        change ((1 : ℝ)*pair X 1 0) ≤ (44881/50000 : ℝ)*((1 : ℝ)*pair X 1 1)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s1_1])
    change lpNorm p (pair X 1) ≤ ((1 : ℝ)*pair X 1 1)+(10180628802683/70126562500000 : ℝ)*((1 : ℝ)*pair X 1 0)+(479393882718157/4488100000000000 : ℝ)*((-1 : ℝ)*pair X 1 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s2_pow2 : (73149/100000 : ℝ) ^ (65/16 : ℝ) ≤ (438698979472955447/1562500000000000000 : ℝ) := by
    have hpowers : (73149/100000 : ℝ)^65 ≤ (438698979472955447/1562500000000000000 : ℝ)^16 := by
      have hnat : (73149 : ℕ)^65*1562500000000000000^16 ≤ 438698979472955447^16*100000^65 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        73149 100000 438698979472955447 1562500000000000000 65 16 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (73149/100000 : ℝ)) (X := (438698979472955447/1562500000000000000 : ℝ)) (by norm_num) (by norm_num) 65 16 (by norm_num) hpowers
    exact h
  have s2_corner2a : (2001198979472955447/1562500000000000000 : ℝ) ≤ (5314032655856987/5000000000000000 : ℝ) ^ (65/16 : ℝ) := by
    have hpowers : (2001198979472955447/1562500000000000000 : ℝ)^16 ≤ (5314032655856987/5000000000000000 : ℝ)^65 := by
      have hnat : (2001198979472955447 : ℕ)^16*5000000000000000^65 ≤ 5314032655856987^65*1562500000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2001198979472955447 1562500000000000000 5314032655856987 5000000000000000 16 65 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5314032655856987/5000000000000000 : ℝ)) (X := (2001198979472955447/1562500000000000000 : ℝ)) (by norm_num) 65 16 (by norm_num) hpowers
    exact h
  have s2_corner2b : (1219948979472955447/781250000000000000 : ℝ) ≤ (1115946771397283/1000000000000000 : ℝ) ^ (65/16 : ℝ) := by
    have hpowers : (1219948979472955447/781250000000000000 : ℝ)^16 ≤ (1115946771397283/1000000000000000 : ℝ)^65 := by
      have hnat : (1219948979472955447 : ℕ)^16*1000000000000000^65 ≤ 1115946771397283^65*781250000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        1219948979472955447 781250000000000000 1115946771397283 1000000000000000 16 65 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (1115946771397283/1000000000000000 : ℝ)) (X := (1219948979472955447/781250000000000000 : ℝ)) (by norm_num) 65 16 (by norm_num) hpowers
    exact h
  have major_s2_2 : P 2 ≤ ((-1 : ℝ)*(X 0 2+X 1 2))+(104677551952329/1219150000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 1 0))+(66425300282357/914362500000000 : ℝ)*((1 : ℝ)*(X 0 1+X 1 1)) := by
    have hh := chart_majorant (a := (65/16 : ℝ)) (rho := (73149/100000 : ℝ)) (alpha := (104677551952329/1219150000000000 : ℝ)) (beta := (66425300282357/914362500000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s2_pow2,s2_corner2a]) (by linarith only [s2_pow2,s2_corner2b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, false]] hX 2 (by
        change ((1 : ℝ)*pair X 2 0) ≤ (73149/100000 : ℝ)*((-1 : ℝ)*pair X 2 2)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s1_2])
    change lpNorm p (pair X 2) ≤ ((-1 : ℝ)*pair X 2 2)+(104677551952329/1219150000000000 : ℝ)*((1 : ℝ)*pair X 2 0)+(66425300282357/914362500000000 : ℝ)*((1 : ℝ)*pair X 2 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have sp_s2_0 : ((-345728299/10000000000 : ℝ)*X 0 0+(4462130971/10000000000 : ℝ)*X 0 1+(-3580633723/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c302054_s2_s2_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_1 : ((2913494041/5000000000 : ℝ)*X 1 0+(-1794500099/10000000000 : ℝ)*X 1 1+(-5053692709/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c302054_s2_s2_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_2 : ((560951143/1000000000 : ℝ)*X 2 0+(2773867197/5000000000 : ℝ)*X 2 1+(55841137/400000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c302054_s2_s2_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_6 : ((1098921511/2000000000 : ℝ)*X 0 0+(5448880909/10000000000 : ℝ)*X 0 1+(-858404263/5000000000 : ℝ)*X 0 2+(1098921511/2000000000 : ℝ)*X 1 0+(5448880909/10000000000 : ℝ)*X 1 1+(-858404263/5000000000 : ℝ)*X 1 2+(1098921511/2000000000 : ℝ)*X 2 0+(5448880909/10000000000 : ℝ)*X 2 1+(-858404263/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c302054_s2_s2_6 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_7 : ((-7256199/625000000 : ℝ)*X 0 0+(506898427/2500000000 : ℝ)*X 0 1+(-9042040847/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c302054_s2_s2_7 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_8 : ((12343343/31250000 : ℝ)*X 1 0+(-134533349/1250000000 : ℝ)*X 1 1+(-7247799627/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c302054_s2_s2_8 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_9 : ((868180317/2500000000 : ℝ)*X 2 0+(990006197/1250000000 : ℝ)*X 2 1+(116055553/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c302054_s2_s2_9 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_13 : ((3778484811/10000000000 : ℝ)*X 0 0+(3805434543/5000000000 : ℝ)*X 0 1+(-313536221/5000000000 : ℝ)*X 0 2+(3778484811/10000000000 : ℝ)*X 1 0+(3805434543/5000000000 : ℝ)*X 1 1+(-313536221/5000000000 : ℝ)*X 1 2+(3778484811/10000000000 : ℝ)*X 2 0+(3805434543/5000000000 : ℝ)*X 2 1+(-313536221/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c302054_s2_s2_13 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_14 : ((1868891/10000000000 : ℝ)*X 0 0+(2223506043/10000000000 : ℝ)*X 0 1+(-8940333013/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c302054_s2_s2_14 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_15 : ((134797193/400000000 : ℝ)*X 1 0+(-2140910673/10000000000 : ℝ)*X 1 1+(-1411591533/2000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c302054_s2_s2_15 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_16 : ((983802587/1250000000 : ℝ)*X 2 0+(3187321897/10000000000 : ℝ)*X 2 1+(206575559/2000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c302054_s2_s2_16 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_20 : ((7309709367/10000000000 : ℝ)*X 0 0+(1911122507/5000000000 : ℝ)*X 0 1+(-28843163/250000000 : ℝ)*X 0 2+(7309709367/10000000000 : ℝ)*X 1 0+(1911122507/5000000000 : ℝ)*X 1 1+(-28843163/250000000 : ℝ)*X 1 2+(7309709367/10000000000 : ℝ)*X 2 0+(1911122507/5000000000 : ℝ)*X 2 1+(-28843163/250000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c302054_s2_s2_20 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_21 : ((27640893/10000000000 : ℝ)*X 0 0+(3112357499/5000000000 : ℝ)*X 0 1+(-223838413/400000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c302054_s2_s2_21 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_22 : ((3927277327/5000000000 : ℝ)*X 1 0+(-68343959/400000000 : ℝ)*X 1 1+(-670110231/2500000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c302054_s2_s2_22 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_23 : ((1749023967/5000000000 : ℝ)*X 2 0+(6782396993/10000000000 : ℝ)*X 2 1+(2388518871/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c302054_s2_s2_23 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_27 : ((3606350263/5000000000 : ℝ)*X 0 0+(3712598761/10000000000 : ℝ)*X 0 1+(-36877619/250000000 : ℝ)*X 0 2+(3606350263/5000000000 : ℝ)*X 1 0+(3712598761/10000000000 : ℝ)*X 1 1+(-36877619/250000000 : ℝ)*X 1 2+(3606350263/5000000000 : ℝ)*X 2 0+(3712598761/10000000000 : ℝ)*X 2 1+(-36877619/250000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c302054_s2_s2_27 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have ratio_s2_0 : (0 : ℝ) ≤ ((75729/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(75729/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (20687720349901069687951842121/1886246325725000000000000000000000 : ℝ) := by norm_num
    linear_combination (552096522089/1000000000000 : ℝ)*(base7) + (876251/1000000000000 : ℝ)*(base50) + (226009837829/1000000000000 : ℝ)*(base60) + (986272119869/500000000000 : ℝ)*(major_s2_0) + (986272119869/500000000000 : ℝ)*(major_s2_1) + (986272119869/500000000000 : ℝ)*(major_s2_2) + (1324057/100000000000 : ℝ)*(sp_s2_1) + (8217527/500000000000 : ℝ)*(sp_s2_6) + (2284130343271/1000000000000 : ℝ)*(sp_s2_7) + (2284538381409/1000000000000 : ℝ)*(sp_s2_8) + (71392138303/31250000000 : ℝ)*(sp_s2_9) + (1874426564033/1000000000000 : ℝ)*(sp_s2_13) + (421278707/1000000000000 : ℝ)*(sp_s2_14) + (1598141/500000000000 : ℝ)*(sp_s2_23) + (661173238499/500000000000 : ℝ)*(f.failure) + (1142275810989/500000000000 : ℝ)*(f.sum) + (50758634023058901/184853618750000000000000000000 : ℝ)*base63 + (2993724856636079/3657450000000000000000000000 : ℝ)*base65 + (1026127262473643/2244050000000000000000000000 : ℝ)*base66 + (57214973519593/1219150000000000000000000000 : ℝ)*base68 + (4793778493505621771/9330154950000000000000000000000 : ℝ)*base71 + (1807342969721/216835000000000000000000000 : ℝ)*base72 + (2222484597911883/2244050000000000000000000000 : ℝ)*base75 + (94928545165343/127550000000000000000000000 : ℝ)*base77 + (16030474523740658367/48658858175000000000000000000000 : ℝ)*base79 + (1/1000000000000 : ℝ)*base83 + (417/5000000000000000 : ℝ)*base86 + (417/5000000000000000 : ℝ)*base88 + (417/5000000000000000 : ℝ)*base90 + hcertificate_margin
  have ratio_s2_1 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(39817/50000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(39817/50000 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (3163914715978884975573/433670000000000000000000000 : ℝ) := by norm_num
    linear_combination (762761209967/1000000000000 : ℝ)*(base7) + (33387/250000000000 : ℝ)*(base39) + (94184847079/1000000000000 : ℝ)*(base60) + (1035181325279/500000000000 : ℝ)*(major_s2_0) + (1035181325279/500000000000 : ℝ)*(major_s2_1) + (1035181325279/500000000000 : ℝ)*(major_s2_2) + (346667/100000000000 : ℝ)*(sp_s2_0) + (137683/25000000000 : ℝ)*(sp_s2_1) + (27403641/1000000000000 : ℝ)*(sp_s2_8) + (571392105873/250000000000 : ℝ)*(sp_s2_14) + (2285538979201/1000000000000 : ℝ)*(sp_s2_15) + (1142785945081/500000000000 : ℝ)*(sp_s2_16) + (1075333156071/500000000000 : ℝ)*(sp_s2_20) + (16497717/1000000000000 : ℝ)*(sp_s2_27) + (1387921599891/1000000000000 : ℝ)*(f.failure) + (1142785945081/500000000000 : ℝ)*(f.sum) + (40431834569480607/92426809375000000000000000000 : ℝ)*base62 + (1127552291229329/3657450000000000000000000000 : ℝ)*base65 + (982104096751523/2244050000000000000000000000 : ℝ)*base66 + (63377124623467/1219150000000000000000000000 : ℝ)*base69 + (2724326054539067569/9330154950000000000000000000000 : ℝ)*base70 + (55169134111671/433670000000000000000000000 : ℝ)*base73 + (18881536285301/280506250000000000000000000 : ℝ)*base75 + (17329591621549/63775000000000000000000000 : ℝ)*base77 + (7124155384306011423/12164714543750000000000000000000 : ℝ)*base79 + (5953/10000000000000000 : ℝ)*base86 + (5953/10000000000000000 : ℝ)*base88 + (5953/10000000000000000 : ℝ)*base90 + (1/1000000000000 : ℝ)*base93 + hcertificate_margin
  have ratio_s2_2 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-63459/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-63459/100000 : ℝ)*X 1 2) := by
    have hcertificate_margin : (0 : ℝ) ≤ (200050735120556424223791791543/16033093768662500000000000000000000 : ℝ) := by norm_num
    linear_combination (724444839069/1000000000000 : ℝ)*(base7) + (51679490549/250000000000 : ℝ)*(base39) + (934383173201/500000000000 : ℝ)*(major_s2_0) + (467191589273/250000000000 : ℝ)*(major_s2_1) + (934383173201/500000000000 : ℝ)*(major_s2_2) + (10033733/500000000000 : ℝ)*(sp_s2_2) + (60483/12500000000 : ℝ)*(sp_s2_6) + (22459037/1000000000000 : ℝ)*(sp_s2_9) + (32787003/200000000000 : ℝ)*(sp_s2_20) + (1020496783279/500000000000 : ℝ)*(sp_s2_21) + (510248388967/250000000000 : ℝ)*(sp_s2_22) + (1020475520027/500000000000 : ℝ)*(sp_s2_23) + (395410464997/200000000000 : ℝ)*(sp_s2_27) + (1252776259571/1000000000000 : ℝ)*(f.failure) + (510248388967/250000000000 : ℝ)*(f.sum) + (182725974630062033/1478828950000000000000000000000 : ℝ)*base62 + (67769465848999/3657450000000000000000000000 : ℝ)*base64 + (299661519792057/561012500000000000000000000 : ℝ)*base67 + (300021645932347/1219150000000000000000000000 : ℝ)*base68 + (4470314015502953/18222958886718750000000000000 : ℝ)*base70 + (329464116136597/433670000000000000000000000 : ℝ)*base73 + (384853269138783/2244050000000000000000000000 : ℝ)*base74 + (40769210579451/63775000000000000000000000 : ℝ)*base77 + (50627813487878931211/97317716350000000000000000000000 : ℝ)*base79 + (1069/100000000000 : ℝ)*base81 + (10689/1000000000000 : ℝ)*base85 + (607/10000000000000000 : ℝ)*base87 + (106899393/10000000000000000 : ℝ)*base88 + (607/10000000000000000 : ℝ)*base91 + hcertificate_margin
  exact ⟨ratio_s2_0,ratio_s2_1,ratio_s2_2⟩

end HlawkaSchatten.DiagonalCutoff4

theorem solution (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (14917/10000 : ℝ) (36753/20000 : ℝ) (4769/6250 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, false]])
    (hprev1 : (0 : ℝ) ≤ ((43367/50000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(43367/50000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(44881/50000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(44881/50000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-73149/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-73149/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((75729/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(75729/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(39817/50000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(39817/50000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-63459/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-63459/100000 : ℝ)*X 1 2) := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c302054_s2 p hpa hpb X hX hprev1

#print axioms solution
