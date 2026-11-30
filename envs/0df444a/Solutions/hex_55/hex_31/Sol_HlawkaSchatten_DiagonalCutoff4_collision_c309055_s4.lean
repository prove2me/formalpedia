-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c309055_s4
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T22:03:10.84108+00:00
-- url     : https://prove2.me/submissions/3130caf5-4010-4982-a13f-31a49a2da654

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
theorem collision_support_c309055_s4_s4_0 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ)) (x : Fin 3 → ℝ) :
    (-2292294161/10000000000 : ℝ)*x 0 + (5586647441/10000000000 : ℝ)*x 1 + (2378460497/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2292294161/10000000000 : ℝ)^35 ≤ (14815653815823/100000000000000 : ℝ)^27 := by
    have hnat : (2292294161 : ℕ)^35*100000000000000^27 ≤ 14815653815823^27*10000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2292294161 10000000000 14815653815823 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5586647441/10000000000 : ℝ)^35 ≤ (11753660171353/25000000000000 : ℝ)^27 := by
    have hnat : (5586647441 : ℕ)^35*25000000000000^27 ≤ 11753660171353^27*10000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5586647441 10000000000 11753660171353 25000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2378460497/5000000000 : ℝ)^35 ≤ (4771213186863/12500000000000 : ℝ)^27 := by
    have hnat : (2378460497 : ℕ)^35*12500000000000^27 ≤ 4771213186863^27*5000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2378460497 5000000000 4771213186863 12500000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (35/8 : ℝ)) 35 27 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-2292294161/10000000000 : ℝ), (5586647441/10000000000 : ℝ), (2378460497/5000000000 : ℝ)] ![(14815653815823/100000000000000 : ℝ), (11753660171353/25000000000000 : ℝ), (4771213186863/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-2292294161/10000000000 : ℝ)|^35 ≤ (14815653815823/100000000000000 : ℝ)^27
        have hw : |(-2292294161/10000000000 : ℝ)|=(2292294161/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5586647441/10000000000 : ℝ)|^35 ≤ (11753660171353/25000000000000 : ℝ)^27
        have hw : |(5586647441/10000000000 : ℝ)|=(5586647441/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2378460497/5000000000 : ℝ)|^35 ≤ (4771213186863/12500000000000 : ℝ)^27
        have hw : |(2378460497/5000000000 : ℝ)|=(2378460497/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c309055_s4_s4_2 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ)) (x : Fin 3 → ℝ) :
    (2375544383/5000000000 : ℝ)*x 0 + (697139297/1250000000 : ℝ)*x 1 + (-2311918139/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2375544383/5000000000 : ℝ)^35 ≤ (19054526216459/50000000000000 : ℝ)^27 := by
    have hnat : (2375544383 : ℕ)^35*50000000000000^27 ≤ 19054526216459^27*5000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2375544383 5000000000 19054526216459 50000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (697139297/1250000000 : ℝ)^35 ≤ (9382134098821/20000000000000 : ℝ)^27 := by
    have hnat : (697139297 : ℕ)^35*20000000000000^27 ≤ 9382134098821^27*1250000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      697139297 1250000000 9382134098821 20000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2311918139/10000000000 : ℝ)^35 ≤ (2996055412049/20000000000000 : ℝ)^27 := by
    have hnat : (2311918139 : ℕ)^35*20000000000000^27 ≤ 2996055412049^27*10000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2311918139 10000000000 2996055412049 20000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (35/8 : ℝ)) 35 27 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2375544383/5000000000 : ℝ), (697139297/1250000000 : ℝ), (-2311918139/10000000000 : ℝ)] ![(19054526216459/50000000000000 : ℝ), (9382134098821/20000000000000 : ℝ), (2996055412049/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2375544383/5000000000 : ℝ)|^35 ≤ (19054526216459/50000000000000 : ℝ)^27
        have hw : |(2375544383/5000000000 : ℝ)|=(2375544383/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(697139297/1250000000 : ℝ)|^35 ≤ (9382134098821/20000000000000 : ℝ)^27
        have hw : |(697139297/1250000000 : ℝ)|=(697139297/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2311918139/10000000000 : ℝ)|^35 ≤ (2996055412049/20000000000000 : ℝ)^27
        have hw : |(-2311918139/10000000000 : ℝ)|=(2311918139/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c309055_s4_s4_6 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ)) (x : Fin 3 → ℝ) :
    (2942712839/5000000000 : ℝ)*x 0 + (810286213/2000000000 : ℝ)*x 1 + (548704469/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2942712839/5000000000 : ℝ)^35 ≤ (25149764488367/50000000000000 : ℝ)^27 := by
    have hnat : (2942712839 : ℕ)^35*50000000000000^27 ≤ 25149764488367^27*5000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2942712839 5000000000 25149764488367 50000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (810286213/2000000000 : ℝ)^35 ≤ (7749689469137/25000000000000 : ℝ)^27 := by
    have hnat : (810286213 : ℕ)^35*25000000000000^27 ≤ 7749689469137^27*2000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      810286213 2000000000 7749689469137 25000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (548704469/2000000000 : ℝ)^35 ≤ (2337714142061/12500000000000 : ℝ)^27 := by
    have hnat : (548704469 : ℕ)^35*12500000000000^27 ≤ 2337714142061^27*2000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      548704469 2000000000 2337714142061 12500000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (35/8 : ℝ)) 35 27 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2942712839/5000000000 : ℝ), (810286213/2000000000 : ℝ), (548704469/2000000000 : ℝ)] ![(25149764488367/50000000000000 : ℝ), (7749689469137/25000000000000 : ℝ), (2337714142061/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2942712839/5000000000 : ℝ)|^35 ≤ (25149764488367/50000000000000 : ℝ)^27
        have hw : |(2942712839/5000000000 : ℝ)|=(2942712839/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(810286213/2000000000 : ℝ)|^35 ≤ (7749689469137/25000000000000 : ℝ)^27
        have hw : |(810286213/2000000000 : ℝ)|=(810286213/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(548704469/2000000000 : ℝ)|^35 ≤ (2337714142061/12500000000000 : ℝ)^27
        have hw : |(548704469/2000000000 : ℝ)|=(548704469/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c309055_s4_s4_7 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ)) (x : Fin 3 → ℝ) :
    (-2028089827/10000000000 : ℝ)*x 0 + (493556659/1000000000 : ℝ)*x 1 + (5614701379/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2028089827/10000000000 : ℝ)^35 ≤ (6320474604503/50000000000000 : ℝ)^27 := by
    have hnat : (2028089827 : ℕ)^35*50000000000000^27 ≤ 6320474604503^27*10000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2028089827 10000000000 6320474604503 50000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (493556659/1000000000 : ℝ)^35 ≤ (10009535356203/25000000000000 : ℝ)^27 := by
    have hnat : (493556659 : ℕ)^35*25000000000000^27 ≤ 10009535356203^27*1000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      493556659 1000000000 10009535356203 25000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5614701379/10000000000 : ℝ)^35 ≤ (946418186923/2000000000000 : ℝ)^27 := by
    have hnat : (5614701379 : ℕ)^35*2000000000000^27 ≤ 946418186923^27*10000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5614701379 10000000000 946418186923 2000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (35/8 : ℝ)) 35 27 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-2028089827/10000000000 : ℝ), (493556659/1000000000 : ℝ), (5614701379/10000000000 : ℝ)] ![(6320474604503/50000000000000 : ℝ), (10009535356203/25000000000000 : ℝ), (946418186923/2000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-2028089827/10000000000 : ℝ)|^35 ≤ (6320474604503/50000000000000 : ℝ)^27
        have hw : |(-2028089827/10000000000 : ℝ)|=(2028089827/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(493556659/1000000000 : ℝ)|^35 ≤ (10009535356203/25000000000000 : ℝ)^27
        have hw : |(493556659/1000000000 : ℝ)|=(493556659/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5614701379/10000000000 : ℝ)|^35 ≤ (946418186923/2000000000000 : ℝ)^27
        have hw : |(5614701379/10000000000 : ℝ)|=(5614701379/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c309055_s4_s4_8 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ)) (x : Fin 3 → ℝ) :
    (4609461331/10000000000 : ℝ)*x 0 + (-40079697/500000000 : ℝ)*x 1 + (335255157/500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4609461331/10000000000 : ℝ)^35 ≤ (4580374433799/12500000000000 : ℝ)^27 := by
    have hnat : (4609461331 : ℕ)^35*12500000000000^27 ≤ 4580374433799^27*10000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4609461331 10000000000 4580374433799 12500000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (40079697/500000000 : ℝ)^35 ≤ (3794898643143/100000000000000 : ℝ)^27 := by
    have hnat : (40079697 : ℕ)^35*100000000000000^27 ≤ 3794898643143^27*500000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      40079697 500000000 3794898643143 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (335255157/500000000 : ℝ)^35 ≤ (14890526468231/25000000000000 : ℝ)^27 := by
    have hnat : (335255157 : ℕ)^35*25000000000000^27 ≤ 14890526468231^27*500000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      335255157 500000000 14890526468231 25000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (35/8 : ℝ)) 35 27 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4609461331/10000000000 : ℝ), (-40079697/500000000 : ℝ), (335255157/500000000 : ℝ)] ![(4580374433799/12500000000000 : ℝ), (3794898643143/100000000000000 : ℝ), (14890526468231/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4609461331/10000000000 : ℝ)|^35 ≤ (4580374433799/12500000000000 : ℝ)^27
        have hw : |(4609461331/10000000000 : ℝ)|=(4609461331/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-40079697/500000000 : ℝ)|^35 ≤ (3794898643143/100000000000000 : ℝ)^27
        have hw : |(-40079697/500000000 : ℝ)|=(40079697/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(335255157/500000000 : ℝ)|^35 ≤ (14890526468231/25000000000000 : ℝ)^27
        have hw : |(335255157/500000000 : ℝ)|=(335255157/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c309055_s4_s4_9 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ)) (x : Fin 3 → ℝ) :
    (574858007/1250000000 : ℝ)*x 0 + (787163149/1250000000 : ℝ)*x 1 + (-30018681/200000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (574858007/1250000000 : ℝ)^35 ≤ (36533828501169/100000000000000 : ℝ)^27 := by
    have hnat : (574858007 : ℕ)^35*100000000000000^27 ≤ 36533828501169^27*1250000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      574858007 1250000000 36533828501169 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (787163149/1250000000 : ℝ)^35 ≤ (54909189742921/100000000000000 : ℝ)^27 := by
    have hnat : (787163149 : ℕ)^35*100000000000000^27 ≤ 54909189742921^27*1250000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      787163149 1250000000 54909189742921 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (30018681/200000000 : ℝ)^35 ≤ (8556981747939/100000000000000 : ℝ)^27 := by
    have hnat : (30018681 : ℕ)^35*100000000000000^27 ≤ 8556981747939^27*200000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      30018681 200000000 8556981747939 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (35/8 : ℝ)) 35 27 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(574858007/1250000000 : ℝ), (787163149/1250000000 : ℝ), (-30018681/200000000 : ℝ)] ![(36533828501169/100000000000000 : ℝ), (54909189742921/100000000000000 : ℝ), (8556981747939/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(574858007/1250000000 : ℝ)|^35 ≤ (36533828501169/100000000000000 : ℝ)^27
        have hw : |(574858007/1250000000 : ℝ)|=(574858007/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(787163149/1250000000 : ℝ)|^35 ≤ (54909189742921/100000000000000 : ℝ)^27
        have hw : |(787163149/1250000000 : ℝ)|=(787163149/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-30018681/200000000 : ℝ)|^35 ≤ (8556981747939/100000000000000 : ℝ)^27
        have hw : |(-30018681/200000000 : ℝ)|=(30018681/200000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c309055_s4_s4_13 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ)) (x : Fin 3 → ℝ) :
    (1318748849/2500000000 : ℝ)*x 0 + (1388703509/2500000000 : ℝ)*x 1 + (165191667/1000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1318748849/2500000000 : ℝ)^35 ≤ (8728658714289/20000000000000 : ℝ)^27 := by
    have hnat : (1318748849 : ℕ)^35*20000000000000^27 ≤ 8728658714289^27*2500000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1318748849 2500000000 8728658714289 20000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1388703509/2500000000 : ℝ)^35 ≤ (46667662662701/100000000000000 : ℝ)^27 := by
    have hnat : (1388703509 : ℕ)^35*100000000000000^27 ≤ 46667662662701^27*2500000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1388703509 2500000000 46667662662701 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (165191667/1000000000 : ℝ)^35 ≤ (9689043746593/100000000000000 : ℝ)^27 := by
    have hnat : (165191667 : ℕ)^35*100000000000000^27 ≤ 9689043746593^27*1000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      165191667 1000000000 9689043746593 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (35/8 : ℝ)) 35 27 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1318748849/2500000000 : ℝ), (1388703509/2500000000 : ℝ), (165191667/1000000000 : ℝ)] ![(8728658714289/20000000000000 : ℝ), (46667662662701/100000000000000 : ℝ), (9689043746593/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1318748849/2500000000 : ℝ)|^35 ≤ (8728658714289/20000000000000 : ℝ)^27
        have hw : |(1318748849/2500000000 : ℝ)|=(1318748849/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1388703509/2500000000 : ℝ)|^35 ≤ (46667662662701/100000000000000 : ℝ)^27
        have hw : |(1388703509/2500000000 : ℝ)|=(1388703509/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(165191667/1000000000 : ℝ)|^35 ≤ (9689043746593/100000000000000 : ℝ)^27
        have hw : |(165191667/1000000000 : ℝ)|=(165191667/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c309055_s4_s4_14 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ)) (x : Fin 3 → ℝ) :
    (-696563459/5000000000 : ℝ)*x 0 + (5304561447/10000000000 : ℝ)*x 1 + (712677243/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (696563459/5000000000 : ℝ)^35 ≤ (7768877861597/100000000000000 : ℝ)^27 := by
    have hnat : (696563459 : ℕ)^35*100000000000000^27 ≤ 7768877861597^27*5000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      696563459 5000000000 7768877861597 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5304561447/10000000000 : ℝ)^35 ≤ (21980327094971/50000000000000 : ℝ)^27 := by
    have hnat : (5304561447 : ℕ)^35*50000000000000^27 ≤ 21980327094971^27*10000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5304561447 10000000000 21980327094971 50000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (712677243/1250000000 : ℝ)^35 ≤ (9654093585639/20000000000000 : ℝ)^27 := by
    have hnat : (712677243 : ℕ)^35*20000000000000^27 ≤ 9654093585639^27*1250000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      712677243 1250000000 9654093585639 20000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (35/8 : ℝ)) 35 27 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-696563459/5000000000 : ℝ), (5304561447/10000000000 : ℝ), (712677243/1250000000 : ℝ)] ![(7768877861597/100000000000000 : ℝ), (21980327094971/50000000000000 : ℝ), (9654093585639/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-696563459/5000000000 : ℝ)|^35 ≤ (7768877861597/100000000000000 : ℝ)^27
        have hw : |(-696563459/5000000000 : ℝ)|=(696563459/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5304561447/10000000000 : ℝ)|^35 ≤ (21980327094971/50000000000000 : ℝ)^27
        have hw : |(5304561447/10000000000 : ℝ)|=(5304561447/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(712677243/1250000000 : ℝ)|^35 ≤ (9654093585639/20000000000000 : ℝ)^27
        have hw : |(712677243/1250000000 : ℝ)|=(712677243/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c309055_s4_s4_15 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ)) (x : Fin 3 → ℝ) :
    (2143536503/5000000000 : ℝ)*x 0 + (-655622637/5000000000 : ℝ)*x 1 + (6696407829/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2143536503/5000000000 : ℝ)^35 ≤ (33355811449139/100000000000000 : ℝ)^27 := by
    have hnat : (2143536503 : ℕ)^35*100000000000000^27 ≤ 33355811449139^27*5000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2143536503 5000000000 33355811449139 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (655622637/5000000000 : ℝ)^35 ≤ (359109552967/5000000000000 : ℝ)^27 := by
    have hnat : (655622637 : ℕ)^35*5000000000000^27 ≤ 359109552967^27*5000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      655622637 5000000000 359109552967 5000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (6696407829/10000000000 : ℝ)^35 ≤ (29730998737551/50000000000000 : ℝ)^27 := by
    have hnat : (6696407829 : ℕ)^35*50000000000000^27 ≤ 29730998737551^27*10000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6696407829 10000000000 29730998737551 50000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (35/8 : ℝ)) 35 27 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2143536503/5000000000 : ℝ), (-655622637/5000000000 : ℝ), (6696407829/10000000000 : ℝ)] ![(33355811449139/100000000000000 : ℝ), (359109552967/5000000000000 : ℝ), (29730998737551/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2143536503/5000000000 : ℝ)|^35 ≤ (33355811449139/100000000000000 : ℝ)^27
        have hw : |(2143536503/5000000000 : ℝ)|=(2143536503/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-655622637/5000000000 : ℝ)|^35 ≤ (359109552967/5000000000000 : ℝ)^27
        have hw : |(-655622637/5000000000 : ℝ)|=(655622637/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(6696407829/10000000000 : ℝ)|^35 ≤ (29730998737551/50000000000000 : ℝ)^27
        have hw : |(6696407829/10000000000 : ℝ)|=(6696407829/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c309055_s4_s4_16 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ)) (x : Fin 3 → ℝ) :
    (1424221313/2500000000 : ℝ)*x 0 + (1058993139/2000000000 : ℝ)*x 1 + (-353554233/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1424221313/2500000000 : ℝ)^35 ≤ (24110363839503/50000000000000 : ℝ)^27 := by
    have hnat : (1424221313 : ℕ)^35*50000000000000^27 ≤ 24110363839503^27*2500000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1424221313 2500000000 24110363839503 50000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1058993139/2000000000 : ℝ)^35 ≤ (877151924777/2000000000000 : ℝ)^27 := by
    have hnat : (1058993139 : ℕ)^35*2000000000000^27 ≤ 877151924777^27*2000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1058993139 2000000000 877151924777 2000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (353554233/2500000000 : ℝ)^35 ≤ (495104754243/6250000000000 : ℝ)^27 := by
    have hnat : (353554233 : ℕ)^35*6250000000000^27 ≤ 495104754243^27*2500000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      353554233 2500000000 495104754243 6250000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (35/8 : ℝ)) 35 27 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1424221313/2500000000 : ℝ), (1058993139/2000000000 : ℝ), (-353554233/2500000000 : ℝ)] ![(24110363839503/50000000000000 : ℝ), (877151924777/2000000000000 : ℝ), (495104754243/6250000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1424221313/2500000000 : ℝ)|^35 ≤ (24110363839503/50000000000000 : ℝ)^27
        have hw : |(1424221313/2500000000 : ℝ)|=(1424221313/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1058993139/2000000000 : ℝ)|^35 ≤ (877151924777/2000000000000 : ℝ)^27
        have hw : |(1058993139/2000000000 : ℝ)|=(1058993139/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-353554233/2500000000 : ℝ)|^35 ≤ (495104754243/6250000000000 : ℝ)^27
        have hw : |(-353554233/2500000000 : ℝ)|=(353554233/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c309055_s4_s4_20 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ)) (x : Fin 3 → ℝ) :
    (6991154047/10000000000 : ℝ)*x 0 + (918021271/2500000000 : ℝ)*x 1 + (835456047/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (6991154047/10000000000 : ℝ)^35 ≤ (62876633097277/100000000000000 : ℝ)^27 := by
    have hnat : (6991154047 : ℕ)^35*100000000000000^27 ≤ 62876633097277^27*10000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6991154047 10000000000 62876633097277 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (918021271/2500000000 : ℝ)^35 ≤ (27289651551803/100000000000000 : ℝ)^27 := by
    have hnat : (918021271 : ℕ)^35*100000000000000^27 ≤ 27289651551803^27*2500000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      918021271 2500000000 27289651551803 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (835456047/5000000000 : ℝ)^35 ≤ (9833715347487/100000000000000 : ℝ)^27 := by
    have hnat : (835456047 : ℕ)^35*100000000000000^27 ≤ 9833715347487^27*5000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      835456047 5000000000 9833715347487 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (35/8 : ℝ)) 35 27 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(6991154047/10000000000 : ℝ), (918021271/2500000000 : ℝ), (835456047/5000000000 : ℝ)] ![(62876633097277/100000000000000 : ℝ), (27289651551803/100000000000000 : ℝ), (9833715347487/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(6991154047/10000000000 : ℝ)|^35 ≤ (62876633097277/100000000000000 : ℝ)^27
        have hw : |(6991154047/10000000000 : ℝ)|=(6991154047/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(918021271/2500000000 : ℝ)|^35 ≤ (27289651551803/100000000000000 : ℝ)^27
        have hw : |(918021271/2500000000 : ℝ)|=(918021271/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(835456047/5000000000 : ℝ)|^35 ≤ (9833715347487/100000000000000 : ℝ)^27
        have hw : |(835456047/5000000000 : ℝ)|=(835456047/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c309055_s4_s4_21 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ)) (x : Fin 3 → ℝ) :
    (-34187597/250000000 : ℝ)*x 0 + (6166289391/10000000000 : ℝ)*x 1 + (966983267/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (34187597/250000000 : ℝ)^35 ≤ (7584158522513/100000000000000 : ℝ)^27 := by
    have hnat : (34187597 : ℕ)^35*100000000000000^27 ≤ 7584158522513^27*250000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      34187597 250000000 7584158522513 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (6166289391/10000000000 : ℝ)^35 ≤ (2671645106507/5000000000000 : ℝ)^27 := by
    have hnat : (6166289391 : ℕ)^35*5000000000000^27 ≤ 2671645106507^27*10000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6166289391 10000000000 2671645106507 5000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (966983267/2000000000 : ℝ)^35 ≤ (38982939335679/100000000000000 : ℝ)^27 := by
    have hnat : (966983267 : ℕ)^35*100000000000000^27 ≤ 38982939335679^27*2000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      966983267 2000000000 38982939335679 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (35/8 : ℝ)) 35 27 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-34187597/250000000 : ℝ), (6166289391/10000000000 : ℝ), (966983267/2000000000 : ℝ)] ![(7584158522513/100000000000000 : ℝ), (2671645106507/5000000000000 : ℝ), (38982939335679/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-34187597/250000000 : ℝ)|^35 ≤ (7584158522513/100000000000000 : ℝ)^27
        have hw : |(-34187597/250000000 : ℝ)|=(34187597/250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(6166289391/10000000000 : ℝ)|^35 ≤ (2671645106507/5000000000000 : ℝ)^27
        have hw : |(6166289391/10000000000 : ℝ)|=(6166289391/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(966983267/2000000000 : ℝ)|^35 ≤ (38982939335679/100000000000000 : ℝ)^27
        have hw : |(966983267/2000000000 : ℝ)|=(966983267/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c309055_s4_s4_22 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ)) (x : Fin 3 → ℝ) :
    (573310681/1000000000 : ℝ)*x 0 + (-769132819/10000000000 : ℝ)*x 1 + (1414273319/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (573310681/1000000000 : ℝ)^35 ≤ (24309268967837/50000000000000 : ℝ)^27 := by
    have hnat : (573310681 : ℕ)^35*50000000000000^27 ≤ 24309268967837^27*1000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      573310681 1000000000 24309268967837 50000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (769132819/10000000000 : ℝ)^35 ≤ (3596894228971/100000000000000 : ℝ)^27 := by
    have hnat : (769132819 : ℕ)^35*100000000000000^27 ≤ 3596894228971^27*10000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      769132819 10000000000 3596894228971 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1414273319/2500000000 : ℝ)^35 ≤ (47784567817269/100000000000000 : ℝ)^27 := by
    have hnat : (1414273319 : ℕ)^35*100000000000000^27 ≤ 47784567817269^27*2500000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1414273319 2500000000 47784567817269 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (35/8 : ℝ)) 35 27 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(573310681/1000000000 : ℝ), (-769132819/10000000000 : ℝ), (1414273319/2500000000 : ℝ)] ![(24309268967837/50000000000000 : ℝ), (3596894228971/100000000000000 : ℝ), (47784567817269/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(573310681/1000000000 : ℝ)|^35 ≤ (24309268967837/50000000000000 : ℝ)^27
        have hw : |(573310681/1000000000 : ℝ)|=(573310681/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-769132819/10000000000 : ℝ)|^35 ≤ (3596894228971/100000000000000 : ℝ)^27
        have hw : |(-769132819/10000000000 : ℝ)|=(769132819/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1414273319/2500000000 : ℝ)|^35 ≤ (47784567817269/100000000000000 : ℝ)^27
        have hw : |(1414273319/2500000000 : ℝ)|=(1414273319/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c309055_s4_s4_23 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ)) (x : Fin 3 → ℝ) :
    (2114439373/5000000000 : ℝ)*x 0 + (6329766279/10000000000 : ℝ)*x 1 + (-77698969/400000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2114439373/5000000000 : ℝ)^35 ≤ (4096256718697/12500000000000 : ℝ)^27 := by
    have hnat : (2114439373 : ℕ)^35*12500000000000^27 ≤ 4096256718697^27*5000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2114439373 5000000000 4096256718697 12500000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (6329766279/10000000000 : ℝ)^35 ≤ (55276377982409/100000000000000 : ℝ)^27 := by
    have hnat : (6329766279 : ℕ)^35*100000000000000^27 ≤ 55276377982409^27*10000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6329766279 10000000000 55276377982409 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (77698969/400000000 : ℝ)^35 ≤ (11953568248189/100000000000000 : ℝ)^27 := by
    have hnat : (77698969 : ℕ)^35*100000000000000^27 ≤ 11953568248189^27*400000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      77698969 400000000 11953568248189 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (35/8 : ℝ)) 35 27 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2114439373/5000000000 : ℝ), (6329766279/10000000000 : ℝ), (-77698969/400000000 : ℝ)] ![(4096256718697/12500000000000 : ℝ), (55276377982409/100000000000000 : ℝ), (11953568248189/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2114439373/5000000000 : ℝ)|^35 ≤ (4096256718697/12500000000000 : ℝ)^27
        have hw : |(2114439373/5000000000 : ℝ)|=(2114439373/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(6329766279/10000000000 : ℝ)|^35 ≤ (55276377982409/100000000000000 : ℝ)^27
        have hw : |(6329766279/10000000000 : ℝ)|=(6329766279/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-77698969/400000000 : ℝ)|^35 ≤ (11953568248189/100000000000000 : ℝ)^27
        have hw : |(-77698969/400000000 : ℝ)|=(77698969/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c309055_s4_s4_27 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ)) (x : Fin 3 → ℝ) :
    (3547572863/5000000000 : ℝ)*x 0 + (358219373/1250000000 : ℝ)*x 1 + (2446398147/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (3547572863/5000000000 : ℝ)^35 ≤ (64091688142967/100000000000000 : ℝ)^27 := by
    have hnat : (3547572863 : ℕ)^35*100000000000000^27 ≤ 64091688142967^27*5000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3547572863 5000000000 64091688142967 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (358219373/1250000000 : ℝ)^35 ≤ (19788870161289/100000000000000 : ℝ)^27 := by
    have hnat : (358219373 : ℕ)^35*100000000000000^27 ≤ 19788870161289^27*1250000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      358219373 1250000000 19788870161289 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2446398147/10000000000 : ℝ)^35 ≤ (8059720836919/50000000000000 : ℝ)^27 := by
    have hnat : (2446398147 : ℕ)^35*50000000000000^27 ≤ 8059720836919^27*10000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2446398147 10000000000 8059720836919 50000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (35/8 : ℝ)) 35 27 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(3547572863/5000000000 : ℝ), (358219373/1250000000 : ℝ), (2446398147/10000000000 : ℝ)] ![(64091688142967/100000000000000 : ℝ), (19788870161289/100000000000000 : ℝ), (8059720836919/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(3547572863/5000000000 : ℝ)|^35 ≤ (64091688142967/100000000000000 : ℝ)^27
        have hw : |(3547572863/5000000000 : ℝ)|=(3547572863/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(358219373/1250000000 : ℝ)|^35 ≤ (19788870161289/100000000000000 : ℝ)^27
        have hw : |(358219373/1250000000 : ℝ)|=(358219373/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2446398147/10000000000 : ℝ)|^35 ≤ (8059720836919/50000000000000 : ℝ)^27
        have hw : |(2446398147/10000000000 : ℝ)|=(2446398147/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_c309055_s4 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (159247/100000 : ℝ) (91323/50000 : ℝ) (77509/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, true]])
    (hprev3 : (0 : ℝ) ≤ ((51173/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(51173/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(51859/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(51859/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(3297/6250 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(3297/6250 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((4221/12500 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(4221/12500 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(34687/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(34687/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(17117/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(17117/50000 : ℝ)*X 1 2) := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : RawLinearData _ _ X N P T := raw_linear_data (by linarith : (1 : ℝ) ≤ p) X hX.raw
  have bounds := raw_linear_data_bounds f (by norm_num)
  have main0 : (77509/100000 : ℝ)*P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.main 0
    change (77509/100000 : ℝ)*P 0 ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order0 : 0 ≤ ((1 : ℝ)*(X 1 2+X 2 2)) ∧ ((1 : ℝ)*(X 1 2+X 2 2)) ≤ ((1 : ℝ)*(X 1 1+X 2 1)) ∧ ((1 : ℝ)*(X 1 1+X 2 1)) ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.ordered 0
    change 0 ≤ ((1 : ℝ)*pair X 0 2) ∧ ((1 : ℝ)*pair X 0 2) ≤ ((1 : ℝ)*pair X 0 1) ∧ ((1 : ℝ)*pair X 0 1) ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main1 : (77509/100000 : ℝ)*P 1 ≤ ((1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.main 1
    change (77509/100000 : ℝ)*P 1 ≤ ((1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order1 : 0 ≤ ((-1 : ℝ)*(X 0 2+X 2 2)) ∧ ((-1 : ℝ)*(X 0 2+X 2 2)) ≤ ((1 : ℝ)*(X 0 0+X 2 0)) ∧ ((1 : ℝ)*(X 0 0+X 2 0)) ≤ ((1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.ordered 1
    change 0 ≤ ((-1 : ℝ)*pair X 1 2) ∧ ((-1 : ℝ)*pair X 1 2) ≤ ((1 : ℝ)*pair X 1 0) ∧ ((1 : ℝ)*pair X 1 0) ≤ ((1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main2 : (77509/100000 : ℝ)*P 2 ≤ ((1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.main 2
    change (77509/100000 : ℝ)*P 2 ≤ ((1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order2 : 0 ≤ ((1 : ℝ)*(X 0 1+X 1 1)) ∧ ((1 : ℝ)*(X 0 1+X 1 1)) ≤ ((1 : ℝ)*(X 0 0+X 1 0)) ∧ ((1 : ℝ)*(X 0 0+X 1 0)) ≤ ((1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.ordered 2
    change 0 ≤ ((1 : ℝ)*pair X 2 1) ∧ ((1 : ℝ)*pair X 2 1) ≤ ((1 : ℝ)*pair X 2 0) ∧ ((1 : ℝ)*pair X 2 0) ≤ ((1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have base39 : ((-1 : ℝ)*X 1 2+(-1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order0.1]
  have base40 : ((-1 : ℝ)*X 1 1+(1 : ℝ)*X 1 2+(-1 : ℝ)*X 2 1+(1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order0.2.1]
  have base49 : ((1 : ℝ)*X 0 2+(1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order1.1]
  have base59 : ((-1 : ℝ)*X 0 1+(-1 : ℝ)*X 1 1) ≤ (0 : ℝ) := by
    linarith only [order2.1]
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
  have s4_pow0 : (51173/100000 : ℝ) ^ (69/16 : ℝ) ≤ (5562099923792249269/100000000000000000000 : ℝ) := by
    have hpowers : (51173/100000 : ℝ)^69 ≤ (5562099923792249269/100000000000000000000 : ℝ)^16 := by
      have hnat : (51173 : ℕ)^69*100000000000000000000^16 ≤ 5562099923792249269^16*100000^69 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        51173 100000 5562099923792249269 100000000000000000000 69 16 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (51173/100000 : ℝ)) (X := (5562099923792249269/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 69 16 (by norm_num) hpowers
    exact h
  have s4_corner0a : (105562099923792249269/100000000000000000000 : ℝ) ≤ (10126308061060041/10000000000000000 : ℝ) ^ (69/16 : ℝ) := by
    have hpowers : (105562099923792249269/100000000000000000000 : ℝ)^16 ≤ (10126308061060041/10000000000000000 : ℝ)^69 := by
      have hnat : (105562099923792249269 : ℕ)^16*10000000000000000^69 ≤ 10126308061060041^69*100000000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        105562099923792249269 100000000000000000000 10126308061060041 10000000000000000 16 69 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10126308061060041/10000000000000000 : ℝ)) (X := (105562099923792249269/100000000000000000000 : ℝ)) (by norm_num) 69 16 (by norm_num) hpowers
    exact h
  have s4_corner0b : (55562099923792249269/50000000000000000000 : ℝ) ≤ (1024760306509329/1000000000000000 : ℝ) ^ (69/16 : ℝ) := by
    have hpowers : (55562099923792249269/50000000000000000000 : ℝ)^16 ≤ (1024760306509329/1000000000000000 : ℝ)^69 := by
      have hnat : (55562099923792249269 : ℕ)^16*1000000000000000^69 ≤ 1024760306509329^69*50000000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        55562099923792249269 50000000000000000000 1024760306509329 1000000000000000 16 69 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (1024760306509329/1000000000000000 : ℝ)) (X := (55562099923792249269/50000000000000000000 : ℝ)) (by norm_num) 69 16 (by norm_num) hpowers
    exact h
  have major_s4_0 : P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0))+(126308061060041/5117300000000000 : ℝ)*((1 : ℝ)*(X 1 1+X 2 1))+(121295004033249/5117300000000000 : ℝ)*((1 : ℝ)*(X 1 2+X 2 2)) := by
    have hh := chart_majorant (a := (69/16 : ℝ)) (rho := (51173/100000 : ℝ)) (alpha := (126308061060041/5117300000000000 : ℝ)) (beta := (121295004033249/5117300000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s4_pow0,s4_corner0a]) (by linarith only [s4_pow0,s4_corner0b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, true]] hX 0 (by
        change ((1 : ℝ)*pair X 0 1) ≤ (51173/100000 : ℝ)*((1 : ℝ)*pair X 0 0)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s3_0])
    change lpNorm p (pair X 0) ≤ ((1 : ℝ)*pair X 0 0)+(126308061060041/5117300000000000 : ℝ)*((1 : ℝ)*pair X 0 1)+(121295004033249/5117300000000000 : ℝ)*((1 : ℝ)*pair X 0 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s4_pow1 : (51859/100000 : ℝ) ^ (69/16 : ℝ) ≤ (5890865337546358107/100000000000000000000 : ℝ) := by
    have hpowers : (51859/100000 : ℝ)^69 ≤ (5890865337546358107/100000000000000000000 : ℝ)^16 := by
      have hnat : (51859 : ℕ)^69*100000000000000000000^16 ≤ 5890865337546358107^16*100000^69 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        51859 100000 5890865337546358107 100000000000000000000 69 16 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (51859/100000 : ℝ)) (X := (5890865337546358107/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 69 16 (by norm_num) hpowers
    exact h
  have s4_corner1a : (105890865337546358107/100000000000000000000 : ℝ) ≤ (1266701550810293/1250000000000000 : ℝ) ^ (69/16 : ℝ) := by
    have hpowers : (105890865337546358107/100000000000000000000 : ℝ)^16 ≤ (1266701550810293/1250000000000000 : ℝ)^69 := by
      have hnat : (105890865337546358107 : ℕ)^16*1250000000000000^69 ≤ 1266701550810293^69*100000000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        105890865337546358107 100000000000000000000 1266701550810293 1250000000000000 16 69 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (1266701550810293/1250000000000000 : ℝ)) (X := (105890865337546358107/100000000000000000000 : ℝ)) (by norm_num) 69 16 (by norm_num) hpowers
    exact h
  have s4_corner1b : (55890865337546358107/50000000000000000000 : ℝ) ≤ (5130815860070047/5000000000000000 : ℝ) ^ (69/16 : ℝ) := by
    have hpowers : (55890865337546358107/50000000000000000000 : ℝ)^16 ≤ (5130815860070047/5000000000000000 : ℝ)^69 := by
      have hnat : (55890865337546358107 : ℕ)^16*5000000000000000^69 ≤ 5130815860070047^69*50000000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        55890865337546358107 50000000000000000000 5130815860070047 5000000000000000 16 69 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5130815860070047/5000000000000000 : ℝ)) (X := (55890865337546358107/50000000000000000000 : ℝ)) (by norm_num) 69 16 (by norm_num) hpowers
    exact h
  have major_s4_1 : P 1 ≤ ((1 : ℝ)*(X 0 1+X 2 1))+(16701550810293/648237500000000 : ℝ)*((1 : ℝ)*(X 0 0+X 2 0))+(512077254631/20743600000000 : ℝ)*((-1 : ℝ)*(X 0 2+X 2 2)) := by
    have hh := chart_majorant (a := (69/16 : ℝ)) (rho := (51859/100000 : ℝ)) (alpha := (16701550810293/648237500000000 : ℝ)) (beta := (512077254631/20743600000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s4_pow1,s4_corner1a]) (by linarith only [s4_pow1,s4_corner1b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, true]] hX 1 (by
        change ((1 : ℝ)*pair X 1 0) ≤ (51859/100000 : ℝ)*((1 : ℝ)*pair X 1 1)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s3_1])
    change lpNorm p (pair X 1) ≤ ((1 : ℝ)*pair X 1 1)+(16701550810293/648237500000000 : ℝ)*((1 : ℝ)*pair X 1 0)+(512077254631/20743600000000 : ℝ)*((-1 : ℝ)*pair X 1 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s4_pow2 : (3297/6250 : ℝ) ^ (69/16 : ℝ) ≤ (3170482709699980107/50000000000000000000 : ℝ) := by
    have hpowers : (3297/6250 : ℝ)^69 ≤ (3170482709699980107/50000000000000000000 : ℝ)^16 := by
      have hnat : (3297 : ℕ)^69*50000000000000000000^16 ≤ 3170482709699980107^16*6250^69 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        3297 6250 3170482709699980107 50000000000000000000 69 16 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (3297/6250 : ℝ)) (X := (3170482709699980107/50000000000000000000 : ℝ)) (by norm_num) (by norm_num) 69 16 (by norm_num) hpowers
    exact h
  have s4_corner2a : (53170482709699980107/50000000000000000000 : ℝ) ≤ (405743372332099/400000000000000 : ℝ) ^ (69/16 : ℝ) := by
    have hpowers : (53170482709699980107/50000000000000000000 : ℝ)^16 ≤ (405743372332099/400000000000000 : ℝ)^69 := by
      have hnat : (53170482709699980107 : ℕ)^16*400000000000000^69 ≤ 405743372332099^69*50000000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        53170482709699980107 50000000000000000000 405743372332099 400000000000000 16 69 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (405743372332099/400000000000000 : ℝ)) (X := (53170482709699980107/50000000000000000000 : ℝ)) (by norm_num) 69 16 (by norm_num) hpowers
    exact h
  have s4_corner2b : (28170482709699980107/25000000000000000000 : ℝ) ≤ (10280735382146347/10000000000000000 : ℝ) ^ (69/16 : ℝ) := by
    have hpowers : (28170482709699980107/25000000000000000000 : ℝ)^16 ≤ (10280735382146347/10000000000000000 : ℝ)^69 := by
      have hnat : (28170482709699980107 : ℕ)^16*10000000000000000^69 ≤ 10280735382146347^69*25000000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        28170482709699980107 25000000000000000000 10280735382146347 10000000000000000 16 69 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10280735382146347/10000000000000000 : ℝ)) (X := (28170482709699980107/25000000000000000000 : ℝ)) (by norm_num) 69 16 (by norm_num) hpowers
    exact h
  have major_s4_2 : P 2 ≤ ((1 : ℝ)*(X 0 2+X 1 2))+(1914457444033/70336000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 1 0))+(1428657019207/54950000000000 : ℝ)*((1 : ℝ)*(X 0 1+X 1 1)) := by
    have hh := chart_majorant (a := (69/16 : ℝ)) (rho := (3297/6250 : ℝ)) (alpha := (1914457444033/70336000000000 : ℝ)) (beta := (1428657019207/54950000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s4_pow2,s4_corner2a]) (by linarith only [s4_pow2,s4_corner2b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, true]] hX 2 (by
        change ((1 : ℝ)*pair X 2 0) ≤ (3297/6250 : ℝ)*((1 : ℝ)*pair X 2 2)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s3_2])
    change lpNorm p (pair X 2) ≤ ((1 : ℝ)*pair X 2 2)+(1914457444033/70336000000000 : ℝ)*((1 : ℝ)*pair X 2 0)+(1428657019207/54950000000000 : ℝ)*((1 : ℝ)*pair X 2 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have sp_s4_0 : ((-2292294161/10000000000 : ℝ)*X 0 0+(5586647441/10000000000 : ℝ)*X 0 1+(2378460497/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c309055_s4_s4_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_2 : ((2375544383/5000000000 : ℝ)*X 2 0+(697139297/1250000000 : ℝ)*X 2 1+(-2311918139/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c309055_s4_s4_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_6 : ((2942712839/5000000000 : ℝ)*X 0 0+(810286213/2000000000 : ℝ)*X 0 1+(548704469/2000000000 : ℝ)*X 0 2+(2942712839/5000000000 : ℝ)*X 1 0+(810286213/2000000000 : ℝ)*X 1 1+(548704469/2000000000 : ℝ)*X 1 2+(2942712839/5000000000 : ℝ)*X 2 0+(810286213/2000000000 : ℝ)*X 2 1+(548704469/2000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c309055_s4_s4_6 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_7 : ((-2028089827/10000000000 : ℝ)*X 0 0+(493556659/1000000000 : ℝ)*X 0 1+(5614701379/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c309055_s4_s4_7 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_8 : ((4609461331/10000000000 : ℝ)*X 1 0+(-40079697/500000000 : ℝ)*X 1 1+(335255157/500000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c309055_s4_s4_8 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_9 : ((574858007/1250000000 : ℝ)*X 2 0+(787163149/1250000000 : ℝ)*X 2 1+(-30018681/200000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c309055_s4_s4_9 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_13 : ((1318748849/2500000000 : ℝ)*X 0 0+(1388703509/2500000000 : ℝ)*X 0 1+(165191667/1000000000 : ℝ)*X 0 2+(1318748849/2500000000 : ℝ)*X 1 0+(1388703509/2500000000 : ℝ)*X 1 1+(165191667/1000000000 : ℝ)*X 1 2+(1318748849/2500000000 : ℝ)*X 2 0+(1388703509/2500000000 : ℝ)*X 2 1+(165191667/1000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c309055_s4_s4_13 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_14 : ((-696563459/5000000000 : ℝ)*X 0 0+(5304561447/10000000000 : ℝ)*X 0 1+(712677243/1250000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c309055_s4_s4_14 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_15 : ((2143536503/5000000000 : ℝ)*X 1 0+(-655622637/5000000000 : ℝ)*X 1 1+(6696407829/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c309055_s4_s4_15 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_16 : ((1424221313/2500000000 : ℝ)*X 2 0+(1058993139/2000000000 : ℝ)*X 2 1+(-353554233/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c309055_s4_s4_16 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_20 : ((6991154047/10000000000 : ℝ)*X 0 0+(918021271/2500000000 : ℝ)*X 0 1+(835456047/5000000000 : ℝ)*X 0 2+(6991154047/10000000000 : ℝ)*X 1 0+(918021271/2500000000 : ℝ)*X 1 1+(835456047/5000000000 : ℝ)*X 1 2+(6991154047/10000000000 : ℝ)*X 2 0+(918021271/2500000000 : ℝ)*X 2 1+(835456047/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c309055_s4_s4_20 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_21 : ((-34187597/250000000 : ℝ)*X 0 0+(6166289391/10000000000 : ℝ)*X 0 1+(966983267/2000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c309055_s4_s4_21 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_22 : ((573310681/1000000000 : ℝ)*X 1 0+(-769132819/10000000000 : ℝ)*X 1 1+(1414273319/2500000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c309055_s4_s4_22 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_23 : ((2114439373/5000000000 : ℝ)*X 2 0+(6329766279/10000000000 : ℝ)*X 2 1+(-77698969/400000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c309055_s4_s4_23 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_27 : ((3547572863/5000000000 : ℝ)*X 0 0+(358219373/1250000000 : ℝ)*X 0 1+(2446398147/10000000000 : ℝ)*X 0 2+(3547572863/5000000000 : ℝ)*X 1 0+(358219373/1250000000 : ℝ)*X 1 1+(2446398147/10000000000 : ℝ)*X 1 2+(3547572863/5000000000 : ℝ)*X 2 0+(358219373/1250000000 : ℝ)*X 2 1+(2446398147/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c309055_s4_s4_27 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have ratio_s4_0 : (0 : ℝ) ≤ ((4221/12500 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(4221/12500 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (271305169246197956354012488377/16665742211960000000000000000000000 : ℝ) := by norm_num
    linear_combination (107593429593/200000000000 : ℝ)*(base49) + (1084249/500000000000 : ℝ)*(base60) + (1328712345233/250000000000 : ℝ)*(major_s4_0) + (1328712345233/250000000000 : ℝ)*(major_s4_1) + (1328712345233/250000000000 : ℝ)*(major_s4_2) + (48503047/1000000000000 : ℝ)*(sp_s4_0) + (26083277/1000000000000 : ℝ)*(sp_s4_6) + (7292132880587/1000000000000 : ℝ)*(sp_s4_7) + (7292088878807/1000000000000 : ℝ)*(sp_s4_8) + (1458403462559/200000000000 : ℝ)*(sp_s4_9) + (834365458077/250000000000 : ℝ)*(sp_s4_13) + (4807247/200000000000 : ℝ)*(sp_s4_14) + (58270531/500000000000 : ℝ)*(sp_s4_15) + (7524283/40000000000 : ℝ)*(sp_s4_23) + (667497583117/200000000000 : ℝ)*(f.failure) + (7292205419869/1000000000000 : ℝ)*(f.sum) + (1438562639181054589/3256745200000000000000000000000 : ℝ)*base63 + (428416252943/7850000000000000000000000 : ℝ)*base64 + (20503274924687/64823750000000000000000000 : ℝ)*base67 + (9378001187307/12560000000000000000000000 : ℝ)*base69 + (147128850008048147/401708050000000000000000000000 : ℝ)*base70 + (933376481421939/2558650000000000000000000000 : ℝ)*base73 + (57537752952669/648237500000000000000000000 : ℝ)*base74 + (24293603829377/79957812500000000000000000 : ℝ)*base76 + (11214810071236727103/66344515175000000000000000000000 : ℝ)*base79 + (1/1000000000000 : ℝ)*base85 + (7101/20000000000000000 : ℝ)*base86 + (7101/20000000000000000 : ℝ)*base88 + (7101/20000000000000000 : ℝ)*base90 + hcertificate_margin
  have ratio_s4_1 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(34687/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(34687/100000 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (2642102447329008281987802703629/291650488709300000000000000000000000 : ℝ) := by norm_num
    linear_combination (467423/200000000000 : ℝ)*(base39) + (113049984037/250000000000 : ℝ)*(base49) + (169693/125000000000 : ℝ)*(base60) + (641399288009/125000000000 : ℝ)*(major_s4_0) + (641399288009/125000000000 : ℝ)*(major_s4_1) + (641399288009/125000000000 : ℝ)*(major_s4_2) + (9337241/1000000000000 : ℝ)*(sp_s4_2) + (583447/31250000000 : ℝ)*(sp_s4_7) + (26547311/500000000000 : ℝ)*(sp_s4_8) + (3520103092061/500000000000 : ℝ)*(sp_s4_14) + (1760042939951/250000000000 : ℝ)*(sp_s4_15) + (1408043103437/200000000000 : ℝ)*(sp_s4_16) + (805525619937/250000000000 : ℝ)*(sp_s4_20) + (14563563/250000000000 : ℝ)*(sp_s4_27) + (1611080367/500000000 : ℝ)*(f.failure) + (3520112427213/500000000000 : ℝ)*(f.sum) + (1786984299964444141/11398608200000000000000000000000 : ℝ)*base62 + (19228476856313/27475000000000000000000000 : ℝ)*base64 + (1195122362277/25929500000000000000000000 : ℝ)*base67 + (22439554960859/43960000000000000000000000 : ℝ)*base68 + (238088267702409431/702989087500000000000000000000 : ℝ)*base70 + (343059350950879/639662500000000000000000000 : ℝ)*base72 + (829322073383573/1296475000000000000000000000 : ℝ)*base74 + (1382393579643739/2558650000000000000000000000 : ℝ)*base76 + (53408249092819874781/132689030350000000000000000000000 : ℝ)*base79 + (49/50000000000000 : ℝ)*base87 + (49/50000000000000 : ℝ)*base89 + (49/50000000000000 : ℝ)*base91 + hcertificate_margin
  have ratio_s4_2 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(17117/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(17117/50000 : ℝ)*X 1 2) := by
    have hcertificate_margin : (0 : ℝ) ≤ (306117103907551718976483/35149454375000000000000000000 : ℝ) := by norm_num
    linear_combination (57939105453/500000000000 : ℝ)*(base40) + (107553376511/250000000000 : ℝ)*(base49) + (1206971/250000000000 : ℝ)*(base59) + (975933415853/200000000000 : ℝ)*(major_s4_0) + (975933415853/200000000000 : ℝ)*(major_s4_1) + (975933415853/200000000000 : ℝ)*(major_s4_2) + (18538111/1000000000000 : ℝ)*(sp_s4_0) + (14392687/500000000000 : ℝ)*(sp_s4_2) + (28226437/1000000000000 : ℝ)*(sp_s4_9) + (104590547/1000000000000 : ℝ)*(sp_s4_20) + (6695099841019/1000000000000 : ℝ)*(sp_s4_21) + (669511837913/100000000000 : ℝ)*(sp_s4_22) + (6695061367319/1000000000000 : ℝ)*(sp_s4_23) + (3064108285843/1000000000000 : ℝ)*(sp_s4_27) + (306421287639/100000000000 : ℝ)*(f.failure) + (669511837913/100000000000 : ℝ)*(f.sum) + (311526927592626369/18237773120000000000000000000000 : ℝ)*base62 + (8460014310411/10990000000000000000000000 : ℝ)*base65 + (36044713769983/518590000000000000000000000 : ℝ)*base67 + (155523113261189/351680000000000000000000000 : ℝ)*base69 + (844146452631060433/1124782540000000000000000000000 : ℝ)*base71 + (4673201465377/1023460000000000000000000000 : ℝ)*base72 + (201601177897353/518590000000000000000000000 : ℝ)*base75 + (870903837359779/1023460000000000000000000000 : ℝ)*base77 + (43888176173987385519/53075612140000000000000000000000 : ℝ)*base78 + (2167/10000000000000000 : ℝ)*base86 + (2167/10000000000000000 : ℝ)*base88 + (2167/10000000000000000 : ℝ)*base90 + hcertificate_margin
  exact ⟨ratio_s4_0,ratio_s4_1,ratio_s4_2⟩

end HlawkaSchatten.DiagonalCutoff4

theorem solution (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (159247/100000 : ℝ) (91323/50000 : ℝ) (77509/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, true]])
    (hprev3 : (0 : ℝ) ≤ ((51173/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(51173/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(51859/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(51859/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(3297/6250 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(3297/6250 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((4221/12500 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(4221/12500 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(34687/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(34687/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(17117/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(17117/50000 : ℝ)*X 1 2) := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c309055_s4 p hpa hpb X hX hprev3

#print axioms solution
