-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c302054_s5
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T15:22:39.46928+00:00
-- url     : https://prove2.me/submissions/5d43875d-37a9-41e0-9429-0a3101725251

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
theorem collision_support_c302054_s5_s5_0 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ)) (x : Fin 3 → ℝ) :
    (-370868571/2000000000 : ℝ)*x 0 + (2265993439/5000000000 : ℝ)*x 1 + (-1254088781/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (370868571/2000000000 : ℝ)^33 ≤ (2703652401189/25000000000000 : ℝ)^25 := by
    have hnat : (370868571 : ℕ)^33*25000000000000^25 ≤ 2703652401189^25*2000000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      370868571 2000000000 2703652401189 25000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2265993439/5000000000 : ℝ)^33 ≤ (17590209585361/50000000000000 : ℝ)^25 := by
    have hnat : (2265993439 : ℕ)^33*50000000000000^25 ≤ 17590209585361^25*5000000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2265993439 5000000000 17590209585361 50000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1254088781/2000000000 : ℝ)^33 ≤ (27002485604239/50000000000000 : ℝ)^25 := by
    have hnat : (1254088781 : ℕ)^33*50000000000000^25 ≤ 27002485604239^25*2000000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1254088781 2000000000 27002485604239 50000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (33/8 : ℝ)) 33 25 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-370868571/2000000000 : ℝ), (2265993439/5000000000 : ℝ), (-1254088781/2000000000 : ℝ)] ![(2703652401189/25000000000000 : ℝ), (17590209585361/50000000000000 : ℝ), (27002485604239/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-370868571/2000000000 : ℝ)|^33 ≤ (2703652401189/25000000000000 : ℝ)^25
        have hw : |(-370868571/2000000000 : ℝ)|=(370868571/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2265993439/5000000000 : ℝ)|^33 ≤ (17590209585361/50000000000000 : ℝ)^25
        have hw : |(2265993439/5000000000 : ℝ)|=(2265993439/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1254088781/2000000000 : ℝ)|^33 ≤ (27002485604239/50000000000000 : ℝ)^25
        have hw : |(-1254088781/2000000000 : ℝ)|=(1254088781/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c302054_s5_s5_1 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ)) (x : Fin 3 → ℝ) :
    (5463221909/10000000000 : ℝ)*x 0 + (-2805991773/10000000000 : ℝ)*x 1 + (-37121257/80000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5463221909/10000000000 : ℝ)^33 ≤ (9004559377937/20000000000000 : ℝ)^25 := by
    have hnat : (5463221909 : ℕ)^33*20000000000000^25 ≤ 9004559377937^25*10000000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5463221909 10000000000 9004559377937 20000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2805991773/10000000000 : ℝ)^33 ≤ (4671044964471/25000000000000 : ℝ)^25 := by
    have hnat : (2805991773 : ℕ)^33*25000000000000^25 ≤ 4671044964471^25*10000000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2805991773 10000000000 4671044964471 25000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (37121257/80000000 : ℝ)^33 ≤ (18146511614803/50000000000000 : ℝ)^25 := by
    have hnat : (37121257 : ℕ)^33*50000000000000^25 ≤ 18146511614803^25*80000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      37121257 80000000 18146511614803 50000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (33/8 : ℝ)) 33 25 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5463221909/10000000000 : ℝ), (-2805991773/10000000000 : ℝ), (-37121257/80000000 : ℝ)] ![(9004559377937/20000000000000 : ℝ), (4671044964471/25000000000000 : ℝ), (18146511614803/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5463221909/10000000000 : ℝ)|^33 ≤ (9004559377937/20000000000000 : ℝ)^25
        have hw : |(5463221909/10000000000 : ℝ)|=(5463221909/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2805991773/10000000000 : ℝ)|^33 ≤ (4671044964471/25000000000000 : ℝ)^25
        have hw : |(-2805991773/10000000000 : ℝ)|=(2805991773/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-37121257/80000000 : ℝ)|^33 ≤ (18146511614803/50000000000000 : ℝ)^25
        have hw : |(-37121257/80000000 : ℝ)|=(37121257/80000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c302054_s5_s5_2 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ)) (x : Fin 3 → ℝ) :
    (5114771667/10000000000 : ℝ)*x 0 + (318773677/625000000 : ℝ)*x 1 + (167682797/625000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5114771667/10000000000 : ℝ)^33 ≤ (41271537778721/100000000000000 : ℝ)^25 := by
    have hnat : (5114771667 : ℕ)^33*100000000000000^25 ≤ 41271537778721^25*10000000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5114771667 10000000000 41271537778721 100000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (318773677/625000000 : ℝ)^33 ≤ (41118305953681/100000000000000 : ℝ)^25 := by
    have hnat : (318773677 : ℕ)^33*100000000000000^25 ≤ 41118305953681^25*625000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      318773677 625000000 41118305953681 100000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (167682797/625000000 : ℝ)^33 ≤ (3522031252633/20000000000000 : ℝ)^25 := by
    have hnat : (167682797 : ℕ)^33*20000000000000^25 ≤ 3522031252633^25*625000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      167682797 625000000 3522031252633 20000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (33/8 : ℝ)) 33 25 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5114771667/10000000000 : ℝ), (318773677/625000000 : ℝ), (167682797/625000000 : ℝ)] ![(41271537778721/100000000000000 : ℝ), (41118305953681/100000000000000 : ℝ), (3522031252633/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5114771667/10000000000 : ℝ)|^33 ≤ (41271537778721/100000000000000 : ℝ)^25
        have hw : |(5114771667/10000000000 : ℝ)|=(5114771667/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(318773677/625000000 : ℝ)|^33 ≤ (41118305953681/100000000000000 : ℝ)^25
        have hw : |(318773677/625000000 : ℝ)|=(318773677/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(167682797/625000000 : ℝ)|^33 ≤ (3522031252633/20000000000000 : ℝ)^25
        have hw : |(167682797/625000000 : ℝ)|=(167682797/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c302054_s5_s5_7 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ)) (x : Fin 3 → ℝ) :
    (-2172309/12500000 : ℝ)*x 0 + (2048051213/5000000000 : ℝ)*x 1 + (-6729910823/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2172309/12500000 : ℝ)^33 ≤ (1985387542303/20000000000000 : ℝ)^25 := by
    have hnat : (2172309 : ℕ)^33*20000000000000^25 ≤ 1985387542303^25*12500000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2172309 12500000 1985387542303 20000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2048051213/5000000000 : ℝ)^33 ≤ (384803912871/1250000000000 : ℝ)^25 := by
    have hnat : (2048051213 : ℕ)^33*1250000000000^25 ≤ 384803912871^25*5000000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2048051213 5000000000 384803912871 1250000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (6729910823/10000000000 : ℝ)^33 ≤ (59288749239947/100000000000000 : ℝ)^25 := by
    have hnat : (6729910823 : ℕ)^33*100000000000000^25 ≤ 59288749239947^25*10000000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6729910823 10000000000 59288749239947 100000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (33/8 : ℝ)) 33 25 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-2172309/12500000 : ℝ), (2048051213/5000000000 : ℝ), (-6729910823/10000000000 : ℝ)] ![(1985387542303/20000000000000 : ℝ), (384803912871/1250000000000 : ℝ), (59288749239947/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-2172309/12500000 : ℝ)|^33 ≤ (1985387542303/20000000000000 : ℝ)^25
        have hw : |(-2172309/12500000 : ℝ)|=(2172309/12500000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2048051213/5000000000 : ℝ)|^33 ≤ (384803912871/1250000000000 : ℝ)^25
        have hw : |(2048051213/5000000000 : ℝ)|=(2048051213/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-6729910823/10000000000 : ℝ)|^33 ≤ (59288749239947/100000000000000 : ℝ)^25
        have hw : |(-6729910823/10000000000 : ℝ)|=(6729910823/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c302054_s5_s5_8 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ)) (x : Fin 3 → ℝ) :
    (2640701653/5000000000 : ℝ)*x 0 + (-85359411/400000000 : ℝ)*x 1 + (-5362170001/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2640701653/5000000000 : ℝ)^33 ≤ (43055547833719/100000000000000 : ℝ)^25 := by
    have hnat : (2640701653 : ℕ)^33*100000000000000^25 ≤ 43055547833719^25*5000000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2640701653 5000000000 43055547833719 100000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (85359411/400000000 : ℝ)^33 ≤ (3254413111243/25000000000000 : ℝ)^25 := by
    have hnat : (85359411 : ℕ)^33*25000000000000^25 ≤ 3254413111243^25*400000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      85359411 400000000 3254413111243 25000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5362170001/10000000000 : ℝ)^33 ≤ (21963399851833/50000000000000 : ℝ)^25 := by
    have hnat : (5362170001 : ℕ)^33*50000000000000^25 ≤ 21963399851833^25*10000000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5362170001 10000000000 21963399851833 50000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (33/8 : ℝ)) 33 25 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2640701653/5000000000 : ℝ), (-85359411/400000000 : ℝ), (-5362170001/10000000000 : ℝ)] ![(43055547833719/100000000000000 : ℝ), (3254413111243/25000000000000 : ℝ), (21963399851833/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2640701653/5000000000 : ℝ)|^33 ≤ (43055547833719/100000000000000 : ℝ)^25
        have hw : |(2640701653/5000000000 : ℝ)|=(2640701653/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-85359411/400000000 : ℝ)|^33 ≤ (3254413111243/25000000000000 : ℝ)^25
        have hw : |(-85359411/400000000 : ℝ)|=(85359411/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-5362170001/10000000000 : ℝ)|^33 ≤ (21963399851833/50000000000000 : ℝ)^25
        have hw : |(-5362170001/10000000000 : ℝ)|=(5362170001/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c302054_s5_s5_9 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ)) (x : Fin 3 → ℝ) :
    (4863259397/10000000000 : ℝ)*x 0 + (5871675727/10000000000 : ℝ)*x 1 + (994794451/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4863259397/10000000000 : ℝ)^33 ≤ (19306974280473/50000000000000 : ℝ)^25 := by
    have hnat : (4863259397 : ℕ)^33*50000000000000^25 ≤ 19306974280473^25*10000000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4863259397 10000000000 19306974280473 50000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5871675727/10000000000 : ℝ)^33 ≤ (24759161200431/50000000000000 : ℝ)^25 := by
    have hnat : (5871675727 : ℕ)^33*50000000000000^25 ≤ 24759161200431^25*10000000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5871675727 10000000000 24759161200431 50000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (994794451/5000000000 : ℝ)^33 ≤ (11867729028749/100000000000000 : ℝ)^25 := by
    have hnat : (994794451 : ℕ)^33*100000000000000^25 ≤ 11867729028749^25*5000000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      994794451 5000000000 11867729028749 100000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (33/8 : ℝ)) 33 25 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4863259397/10000000000 : ℝ), (5871675727/10000000000 : ℝ), (994794451/5000000000 : ℝ)] ![(19306974280473/50000000000000 : ℝ), (24759161200431/50000000000000 : ℝ), (11867729028749/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4863259397/10000000000 : ℝ)|^33 ≤ (19306974280473/50000000000000 : ℝ)^25
        have hw : |(4863259397/10000000000 : ℝ)|=(4863259397/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5871675727/10000000000 : ℝ)|^33 ≤ (24759161200431/50000000000000 : ℝ)^25
        have hw : |(5871675727/10000000000 : ℝ)|=(5871675727/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(994794451/5000000000 : ℝ)|^33 ≤ (11867729028749/100000000000000 : ℝ)^25
        have hw : |(994794451/5000000000 : ℝ)|=(994794451/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c302054_s5_s5_13 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ)) (x : Fin 3 → ℝ) :
    (4969208163/10000000000 : ℝ)*x 0 + (5831362077/10000000000 : ℝ)*x 1 + (-1904415823/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4969208163/10000000000 : ℝ)^33 ≤ (19864109249309/50000000000000 : ℝ)^25 := by
    have hnat : (4969208163 : ℕ)^33*50000000000000^25 ≤ 19864109249309^25*10000000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4969208163 10000000000 19864109249309 50000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5831362077/10000000000 : ℝ)^33 ≤ (6133754982969/12500000000000 : ℝ)^25 := by
    have hnat : (5831362077 : ℕ)^33*12500000000000^25 ≤ 6133754982969^25*10000000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5831362077 10000000000 6133754982969 12500000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1904415823/10000000000 : ℝ)^33 ≤ (1400217703091/12500000000000 : ℝ)^25 := by
    have hnat : (1904415823 : ℕ)^33*12500000000000^25 ≤ 1400217703091^25*10000000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1904415823 10000000000 1400217703091 12500000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (33/8 : ℝ)) 33 25 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4969208163/10000000000 : ℝ), (5831362077/10000000000 : ℝ), (-1904415823/10000000000 : ℝ)] ![(19864109249309/50000000000000 : ℝ), (6133754982969/12500000000000 : ℝ), (1400217703091/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4969208163/10000000000 : ℝ)|^33 ≤ (19864109249309/50000000000000 : ℝ)^25
        have hw : |(4969208163/10000000000 : ℝ)|=(4969208163/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5831362077/10000000000 : ℝ)|^33 ≤ (6133754982969/12500000000000 : ℝ)^25
        have hw : |(5831362077/10000000000 : ℝ)|=(5831362077/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1904415823/10000000000 : ℝ)|^33 ≤ (1400217703091/12500000000000 : ℝ)^25
        have hw : |(-1904415823/10000000000 : ℝ)|=(1904415823/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c302054_s5_s5_14 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ)) (x : Fin 3 → ℝ) :
    (-1286171691/10000000000 : ℝ)*x 0 + (1117647631/2500000000 : ℝ)*x 1 + (-1337137789/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1286171691/10000000000 : ℝ)^33 ≤ (6672285319217/100000000000000 : ℝ)^25 := by
    have hnat : (1286171691 : ℕ)^33*100000000000000^25 ≤ 6672285319217^25*10000000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1286171691 10000000000 6672285319217 100000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1117647631/2500000000 : ℝ)^33 ≤ (17276336857153/50000000000000 : ℝ)^25 := by
    have hnat : (1117647631 : ℕ)^33*50000000000000^25 ≤ 17276336857153^25*2500000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1117647631 2500000000 17276336857153 50000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1337137789/2000000000 : ℝ)^33 ≤ (58775040950897/100000000000000 : ℝ)^25 := by
    have hnat : (1337137789 : ℕ)^33*100000000000000^25 ≤ 58775040950897^25*2000000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1337137789 2000000000 58775040950897 100000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (33/8 : ℝ)) 33 25 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1286171691/10000000000 : ℝ), (1117647631/2500000000 : ℝ), (-1337137789/2000000000 : ℝ)] ![(6672285319217/100000000000000 : ℝ), (17276336857153/50000000000000 : ℝ), (58775040950897/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1286171691/10000000000 : ℝ)|^33 ≤ (6672285319217/100000000000000 : ℝ)^25
        have hw : |(-1286171691/10000000000 : ℝ)|=(1286171691/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1117647631/2500000000 : ℝ)|^33 ≤ (17276336857153/50000000000000 : ℝ)^25
        have hw : |(1117647631/2500000000 : ℝ)|=(1117647631/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1337137789/2000000000 : ℝ)|^33 ≤ (58775040950897/100000000000000 : ℝ)^25
        have hw : |(-1337137789/2000000000 : ℝ)|=(1337137789/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c302054_s5_s5_15 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ)) (x : Fin 3 → ℝ) :
    (2463436871/5000000000 : ℝ)*x 0 + (-255691937/1000000000 : ℝ)*x 1 + (-5386605529/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2463436871/5000000000 : ℝ)^33 ≤ (19641031670077/50000000000000 : ℝ)^25 := by
    have hnat : (2463436871 : ℕ)^33*50000000000000^25 ≤ 19641031670077^25*5000000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2463436871 5000000000 19641031670077 50000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (255691937/1000000000 : ℝ)^33 ≤ (2065839117979/12500000000000 : ℝ)^25 := by
    have hnat : (255691937 : ℕ)^33*12500000000000^25 ≤ 2065839117979^25*1000000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      255691937 1000000000 2065839117979 12500000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5386605529/10000000000 : ℝ)^33 ≤ (4419122369523/10000000000000 : ℝ)^25 := by
    have hnat : (5386605529 : ℕ)^33*10000000000000^25 ≤ 4419122369523^25*10000000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5386605529 10000000000 4419122369523 10000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (33/8 : ℝ)) 33 25 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2463436871/5000000000 : ℝ), (-255691937/1000000000 : ℝ), (-5386605529/10000000000 : ℝ)] ![(19641031670077/50000000000000 : ℝ), (2065839117979/12500000000000 : ℝ), (4419122369523/10000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2463436871/5000000000 : ℝ)|^33 ≤ (19641031670077/50000000000000 : ℝ)^25
        have hw : |(2463436871/5000000000 : ℝ)|=(2463436871/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-255691937/1000000000 : ℝ)|^33 ≤ (2065839117979/12500000000000 : ℝ)^25
        have hw : |(-255691937/1000000000 : ℝ)|=(255691937/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-5386605529/10000000000 : ℝ)|^33 ≤ (4419122369523/10000000000000 : ℝ)^25
        have hw : |(-5386605529/10000000000 : ℝ)|=(5386605529/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c302054_s5_s5_16 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ)) (x : Fin 3 → ℝ) :
    (590040393/1000000000 : ℝ)*x 0 + (4851038157/10000000000 : ℝ)*x 1 + (61411037/312500000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (590040393/1000000000 : ℝ)^33 ≤ (24919189107583/50000000000000 : ℝ)^25 := by
    have hnat : (590040393 : ℕ)^33*50000000000000^25 ≤ 24919189107583^25*1000000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      590040393 1000000000 24919189107583 50000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4851038157/10000000000 : ℝ)^33 ≤ (19242956408519/50000000000000 : ℝ)^25 := by
    have hnat : (4851038157 : ℕ)^33*50000000000000^25 ≤ 19242956408519^25*10000000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4851038157 10000000000 19242956408519 50000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (61411037/312500000 : ℝ)^33 ≤ (2918927236911/25000000000000 : ℝ)^25 := by
    have hnat : (61411037 : ℕ)^33*25000000000000^25 ≤ 2918927236911^25*312500000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      61411037 312500000 2918927236911 25000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (33/8 : ℝ)) 33 25 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(590040393/1000000000 : ℝ), (4851038157/10000000000 : ℝ), (61411037/312500000 : ℝ)] ![(24919189107583/50000000000000 : ℝ), (19242956408519/50000000000000 : ℝ), (2918927236911/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(590040393/1000000000 : ℝ)|^33 ≤ (24919189107583/50000000000000 : ℝ)^25
        have hw : |(590040393/1000000000 : ℝ)|=(590040393/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4851038157/10000000000 : ℝ)|^33 ≤ (19242956408519/50000000000000 : ℝ)^25
        have hw : |(4851038157/10000000000 : ℝ)|=(4851038157/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(61411037/312500000 : ℝ)|^33 ≤ (2918927236911/25000000000000 : ℝ)^25
        have hw : |(61411037/312500000 : ℝ)|=(61411037/312500000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c302054_s5_s5_20 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ)) (x : Fin 3 → ℝ) :
    (5808183763/10000000000 : ℝ)*x 0 + (197141367/400000000 : ℝ)*x 1 + (-1992126381/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5808183763/10000000000 : ℝ)^33 ≤ (6101593530327/12500000000000 : ℝ)^25 := by
    have hnat : (5808183763 : ℕ)^33*12500000000000^25 ≤ 6101593530327^25*10000000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5808183763 10000000000 6101593530327 12500000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (197141367/400000000 : ℝ)^33 ≤ (19649769660533/50000000000000 : ℝ)^25 := by
    have hnat : (197141367 : ℕ)^33*50000000000000^25 ≤ 19649769660533^25*400000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      197141367 400000000 19649769660533 50000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1992126381/10000000000 : ℝ)^33 ≤ (2377542484517/20000000000000 : ℝ)^25 := by
    have hnat : (1992126381 : ℕ)^33*20000000000000^25 ≤ 2377542484517^25*10000000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1992126381 10000000000 2377542484517 20000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (33/8 : ℝ)) 33 25 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5808183763/10000000000 : ℝ), (197141367/400000000 : ℝ), (-1992126381/10000000000 : ℝ)] ![(6101593530327/12500000000000 : ℝ), (19649769660533/50000000000000 : ℝ), (2377542484517/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5808183763/10000000000 : ℝ)|^33 ≤ (6101593530327/12500000000000 : ℝ)^25
        have hw : |(5808183763/10000000000 : ℝ)|=(5808183763/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(197141367/400000000 : ℝ)|^33 ≤ (19649769660533/50000000000000 : ℝ)^25
        have hw : |(197141367/400000000 : ℝ)|=(197141367/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1992126381/10000000000 : ℝ)|^33 ≤ (2377542484517/20000000000000 : ℝ)^25
        have hw : |(-1992126381/10000000000 : ℝ)|=(1992126381/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c302054_s5_s5_21 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ)) (x : Fin 3 → ℝ) :
    (-547589007/5000000000 : ℝ)*x 0 + (31930819/62500000 : ℝ)*x 1 + (-777079243/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (547589007/5000000000 : ℝ)^33 ≤ (674574373919/12500000000000 : ℝ)^25 := by
    have hnat : (547589007 : ℕ)^33*12500000000000^25 ≤ 674574373919^25*5000000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      547589007 5000000000 674574373919 12500000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (31930819/62500000 : ℝ)^33 ≤ (41209339491267/100000000000000 : ℝ)^25 := by
    have hnat : (31930819 : ℕ)^33*100000000000000^25 ≤ 41209339491267^25*62500000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      31930819 62500000 41209339491267 100000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (777079243/1250000000 : ℝ)^33 ≤ (5339406550529/10000000000000 : ℝ)^25 := by
    have hnat : (777079243 : ℕ)^33*10000000000000^25 ≤ 5339406550529^25*1250000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      777079243 1250000000 5339406550529 10000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (33/8 : ℝ)) 33 25 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-547589007/5000000000 : ℝ), (31930819/62500000 : ℝ), (-777079243/1250000000 : ℝ)] ![(674574373919/12500000000000 : ℝ), (41209339491267/100000000000000 : ℝ), (5339406550529/10000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-547589007/5000000000 : ℝ)|^33 ≤ (674574373919/12500000000000 : ℝ)^25
        have hw : |(-547589007/5000000000 : ℝ)|=(547589007/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(31930819/62500000 : ℝ)|^33 ≤ (41209339491267/100000000000000 : ℝ)^25
        have hw : |(31930819/62500000 : ℝ)|=(31930819/62500000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-777079243/1250000000 : ℝ)|^33 ≤ (5339406550529/10000000000000 : ℝ)^25
        have hw : |(-777079243/1250000000 : ℝ)|=(777079243/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c302054_s5_s5_22 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ)) (x : Fin 3 → ℝ) :
    (625104201/1000000000 : ℝ)*x 0 + (-564445663/2500000000 : ℝ)*x 1 + (-4237213997/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (625104201/1000000000 : ℝ)^33 ≤ (6723063360443/12500000000000 : ℝ)^25 := by
    have hnat : (625104201 : ℕ)^33*12500000000000^25 ≤ 6723063360443^25*1000000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      625104201 1000000000 6723063360443 12500000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (564445663/2500000000 : ℝ)^33 ≤ (14023629002801/100000000000000 : ℝ)^25 := by
    have hnat : (564445663 : ℕ)^33*100000000000000^25 ≤ 14023629002801^25*2500000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      564445663 2500000000 14023629002801 100000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4237213997/10000000000 : ℝ)^33 ≤ (16095932051277/50000000000000 : ℝ)^25 := by
    have hnat : (4237213997 : ℕ)^33*50000000000000^25 ≤ 16095932051277^25*10000000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4237213997 10000000000 16095932051277 50000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (33/8 : ℝ)) 33 25 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(625104201/1000000000 : ℝ), (-564445663/2500000000 : ℝ), (-4237213997/10000000000 : ℝ)] ![(6723063360443/12500000000000 : ℝ), (14023629002801/100000000000000 : ℝ), (16095932051277/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(625104201/1000000000 : ℝ)|^33 ≤ (6723063360443/12500000000000 : ℝ)^25
        have hw : |(625104201/1000000000 : ℝ)|=(625104201/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-564445663/2500000000 : ℝ)|^33 ≤ (14023629002801/100000000000000 : ℝ)^25
        have hw : |(-564445663/2500000000 : ℝ)|=(564445663/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-4237213997/10000000000 : ℝ)|^33 ≤ (16095932051277/50000000000000 : ℝ)^25
        have hw : |(-4237213997/10000000000 : ℝ)|=(4237213997/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c302054_s5_s5_23 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ)) (x : Fin 3 → ℝ) :
    (2441994167/5000000000 : ℝ)*x 0 + (5209272873/10000000000 : ℝ)*x 1 + (565820957/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2441994167/5000000000 : ℝ)^33 ≤ (19415675280269/50000000000000 : ℝ)^25 := by
    have hnat : (2441994167 : ℕ)^33*50000000000000^25 ≤ 19415675280269^25*5000000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2441994167 5000000000 19415675280269 50000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5209272873/10000000000 : ℝ)^33 ≤ (42281051722679/100000000000000 : ℝ)^25 := by
    have hnat : (5209272873 : ℕ)^33*100000000000000^25 ≤ 42281051722679^25*10000000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5209272873 10000000000 42281051722679 100000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (565820957/2000000000 : ℝ)^33 ≤ (590237428203/3125000000000 : ℝ)^25 := by
    have hnat : (565820957 : ℕ)^33*3125000000000^25 ≤ 590237428203^25*2000000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      565820957 2000000000 590237428203 3125000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (33/8 : ℝ)) 33 25 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2441994167/5000000000 : ℝ), (5209272873/10000000000 : ℝ), (565820957/2000000000 : ℝ)] ![(19415675280269/50000000000000 : ℝ), (42281051722679/100000000000000 : ℝ), (590237428203/3125000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2441994167/5000000000 : ℝ)|^33 ≤ (19415675280269/50000000000000 : ℝ)^25
        have hw : |(2441994167/5000000000 : ℝ)|=(2441994167/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5209272873/10000000000 : ℝ)|^33 ≤ (42281051722679/100000000000000 : ℝ)^25
        have hw : |(5209272873/10000000000 : ℝ)|=(5209272873/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(565820957/2000000000 : ℝ)|^33 ≤ (590237428203/3125000000000 : ℝ)^25
        have hw : |(565820957/2000000000 : ℝ)|=(565820957/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c302054_s5_s5_27 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ)) (x : Fin 3 → ℝ) :
    (5576604553/10000000000 : ℝ)*x 0 + (611348553/1250000000 : ℝ)*x 1 + (-2356306221/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5576604553/10000000000 : ℝ)^33 ≤ (46260273988101/100000000000000 : ℝ)^25 := by
    have hnat : (5576604553 : ℕ)^33*100000000000000^25 ≤ 46260273988101^25*10000000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5576604553 10000000000 46260273988101 100000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (611348553/1250000000 : ℝ)^33 ≤ (7780546658881/20000000000000 : ℝ)^25 := by
    have hnat : (611348553 : ℕ)^33*20000000000000^25 ≤ 7780546658881^25*1250000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      611348553 1250000000 7780546658881 20000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2356306221/10000000000 : ℝ)^33 ≤ (7418496356809/50000000000000 : ℝ)^25 := by
    have hnat : (2356306221 : ℕ)^33*50000000000000^25 ≤ 7418496356809^25*10000000000^33 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2356306221 10000000000 7418496356809 50000000000000 33 25 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (33/8 : ℝ)) 33 25 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5576604553/10000000000 : ℝ), (611348553/1250000000 : ℝ), (-2356306221/10000000000 : ℝ)] ![(46260273988101/100000000000000 : ℝ), (7780546658881/20000000000000 : ℝ), (7418496356809/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5576604553/10000000000 : ℝ)|^33 ≤ (46260273988101/100000000000000 : ℝ)^25
        have hw : |(5576604553/10000000000 : ℝ)|=(5576604553/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(611348553/1250000000 : ℝ)|^33 ≤ (7780546658881/20000000000000 : ℝ)^25
        have hw : |(611348553/1250000000 : ℝ)|=(611348553/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2356306221/10000000000 : ℝ)|^33 ≤ (7418496356809/50000000000000 : ℝ)^25
        have hw : |(-2356306221/10000000000 : ℝ)|=(2356306221/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_c302054_s5 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (14917/10000 : ℝ) (36753/20000 : ℝ) (4769/6250 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, false]])
    (hprev4 : (0 : ℝ) ≤ ((44621/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(44621/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(9303/20000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(9303/20000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-15807/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-15807/50000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((28767/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(28767/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(5987/20000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(5987/20000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-1919/10000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-1919/10000 : ℝ)*X 1 2) := by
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
  rcases hprev4 with ⟨ratio_s4_0,ratio_s4_1,ratio_s4_2⟩
  have s5_pow0 : (44621/100000 : ℝ) ^ (65/16 : ℝ) ≤ (942309155890147781/25000000000000000000 : ℝ) := by
    have hpowers : (44621/100000 : ℝ)^65 ≤ (942309155890147781/25000000000000000000 : ℝ)^16 := by
      have hnat : (44621 : ℕ)^65*25000000000000000000^16 ≤ 942309155890147781^16*100000^65 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        44621 100000 942309155890147781 25000000000000000000 65 16 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (44621/100000 : ℝ)) (X := (942309155890147781/25000000000000000000 : ℝ)) (by norm_num) (by norm_num) 65 16 (by norm_num) hpowers
    exact h
  have s5_corner0a : (25942309155890147781/25000000000000000000 : ℝ) ≤ (2018298273675459/2000000000000000 : ℝ) ^ (65/16 : ℝ) := by
    have hpowers : (25942309155890147781/25000000000000000000 : ℝ)^16 ≤ (2018298273675459/2000000000000000 : ℝ)^65 := by
      have hnat : (25942309155890147781 : ℕ)^16*2000000000000000^65 ≤ 2018298273675459^65*25000000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        25942309155890147781 25000000000000000000 2018298273675459 2000000000000000 16 65 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2018298273675459/2000000000000000 : ℝ)) (X := (25942309155890147781/25000000000000000000 : ℝ)) (by norm_num) 65 16 (by norm_num) hpowers
    exact h
  have s5_corner0b : (13442309155890147781/12500000000000000000 : ℝ) ≤ (254512768911173/250000000000000 : ℝ) ^ (65/16 : ℝ) := by
    have hpowers : (13442309155890147781/12500000000000000000 : ℝ)^16 ≤ (254512768911173/250000000000000 : ℝ)^65 := by
      have hnat : (13442309155890147781 : ℕ)^16*250000000000000^65 ≤ 254512768911173^65*12500000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        13442309155890147781 12500000000000000000 254512768911173 250000000000000 16 65 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (254512768911173/250000000000000 : ℝ)) (X := (13442309155890147781/12500000000000000000 : ℝ)) (by norm_num) 65 16 (by norm_num) hpowers
    exact h
  have major_s5_0 : P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0))+(18298273675459/892420000000000 : ℝ)*((1 : ℝ)*(X 1 1+X 2 1))+(712155104557/35696800000000 : ℝ)*((1 : ℝ)*(X 1 2+X 2 2)) := by
    have hh := chart_majorant (a := (65/16 : ℝ)) (rho := (44621/100000 : ℝ)) (alpha := (18298273675459/892420000000000 : ℝ)) (beta := (712155104557/35696800000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s5_pow0,s5_corner0a]) (by linarith only [s5_pow0,s5_corner0b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, false]] hX 0 (by
        change ((1 : ℝ)*pair X 0 1) ≤ (44621/100000 : ℝ)*((1 : ℝ)*pair X 0 0)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s4_0])
    change lpNorm p (pair X 0) ≤ ((1 : ℝ)*pair X 0 0)+(18298273675459/892420000000000 : ℝ)*((1 : ℝ)*pair X 0 1)+(712155104557/35696800000000 : ℝ)*((1 : ℝ)*pair X 0 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s5_pow1 : (9303/20000 : ℝ) ^ (65/16 : ℝ) ≤ (4462689440555640873/100000000000000000000 : ℝ) := by
    have hpowers : (9303/20000 : ℝ)^65 ≤ (4462689440555640873/100000000000000000000 : ℝ)^16 := by
      have hnat : (9303 : ℕ)^65*100000000000000000000^16 ≤ 4462689440555640873^16*20000^65 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        9303 20000 4462689440555640873 100000000000000000000 65 16 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (9303/20000 : ℝ)) (X := (4462689440555640873/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 65 16 (by norm_num) hpowers
    exact h
  have s5_corner1a : (104462689440555640873/100000000000000000000 : ℝ) ≤ (1263506225192291/1250000000000000 : ℝ) ^ (65/16 : ℝ) := by
    have hpowers : (104462689440555640873/100000000000000000000 : ℝ)^16 ≤ (1263506225192291/1250000000000000 : ℝ)^65 := by
      have hnat : (104462689440555640873 : ℕ)^16*1250000000000000^65 ≤ 1263506225192291^65*100000000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        104462689440555640873 100000000000000000000 1263506225192291 1250000000000000 16 65 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (1263506225192291/1250000000000000 : ℝ)) (X := (104462689440555640873/100000000000000000000 : ℝ)) (by norm_num) 65 16 (by norm_num) hpowers
    exact h
  have s5_corner1b : (54462689440555640873/50000000000000000000 : ℝ) ≤ (5106336961162689/5000000000000000 : ℝ) ^ (65/16 : ℝ) := by
    have hpowers : (54462689440555640873/50000000000000000000 : ℝ)^16 ≤ (5106336961162689/5000000000000000 : ℝ)^65 := by
      have hnat : (54462689440555640873 : ℕ)^16*5000000000000000^65 ≤ 5106336961162689^65*50000000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        54462689440555640873 50000000000000000000 5106336961162689 5000000000000000 16 65 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5106336961162689/5000000000000000 : ℝ)) (X := (54462689440555640873/50000000000000000000 : ℝ)) (by norm_num) 65 16 (by norm_num) hpowers
    exact h
  have major_s5_1 : P 1 ≤ ((1 : ℝ)*(X 0 1+X 2 1))+(4502075064097/193812500000000 : ℝ)*((1 : ℝ)*(X 0 0+X 2 0))+(2092482415741/93030000000000 : ℝ)*((-1 : ℝ)*(X 0 2+X 2 2)) := by
    have hh := chart_majorant (a := (65/16 : ℝ)) (rho := (9303/20000 : ℝ)) (alpha := (4502075064097/193812500000000 : ℝ)) (beta := (2092482415741/93030000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s5_pow1,s5_corner1a]) (by linarith only [s5_pow1,s5_corner1b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, false]] hX 1 (by
        change ((1 : ℝ)*pair X 1 0) ≤ (9303/20000 : ℝ)*((1 : ℝ)*pair X 1 1)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s4_1])
    change lpNorm p (pair X 1) ≤ ((1 : ℝ)*pair X 1 1)+(4502075064097/193812500000000 : ℝ)*((1 : ℝ)*pair X 1 0)+(2092482415741/93030000000000 : ℝ)*((-1 : ℝ)*pair X 1 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s5_pow2 : (15807/50000 : ℝ) ^ (65/16 : ℝ) ≤ (185904651802552759/20000000000000000000 : ℝ) := by
    have hpowers : (15807/50000 : ℝ)^65 ≤ (185904651802552759/20000000000000000000 : ℝ)^16 := by
      have hnat : (15807 : ℕ)^65*20000000000000000000^16 ≤ 185904651802552759^16*50000^65 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        15807 50000 185904651802552759 20000000000000000000 65 16 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (15807/50000 : ℝ)) (X := (185904651802552759/20000000000000000000 : ℝ)) (by norm_num) (by norm_num) 65 16 (by norm_num) hpowers
    exact h
  have s5_corner2a : (20185904651802552759/20000000000000000000 : ℝ) ≤ (501140042064597/500000000000000 : ℝ) ^ (65/16 : ℝ) := by
    have hpowers : (20185904651802552759/20000000000000000000 : ℝ)^16 ≤ (501140042064597/500000000000000 : ℝ)^65 := by
      have hnat : (20185904651802552759 : ℕ)^16*500000000000000^65 ≤ 501140042064597^65*20000000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        20185904651802552759 20000000000000000000 501140042064597 500000000000000 16 65 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (501140042064597/500000000000000 : ℝ)) (X := (20185904651802552759/20000000000000000000 : ℝ)) (by norm_num) 65 16 (by norm_num) hpowers
    exact h
  have s5_corner2b : (10185904651802552759/10000000000000000000 : ℝ) ≤ (10045443929682499/10000000000000000 : ℝ) ^ (65/16 : ℝ) := by
    have hpowers : (10185904651802552759/10000000000000000000 : ℝ)^16 ≤ (10045443929682499/10000000000000000 : ℝ)^65 := by
      have hnat : (10185904651802552759 : ℕ)^16*10000000000000000^65 ≤ 10045443929682499^65*10000000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        10185904651802552759 10000000000000000000 10045443929682499 10000000000000000 16 65 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10045443929682499/10000000000000000 : ℝ)) (X := (10185904651802552759/10000000000000000000 : ℝ)) (by norm_num) 65 16 (by norm_num) hpowers
    exact h
  have major_s5_2 : P 2 ≤ ((-1 : ℝ)*(X 0 2+X 1 2))+(1140042064597/158070000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 1 0))+(22643088390559/3161400000000000 : ℝ)*((1 : ℝ)*(X 0 1+X 1 1)) := by
    have hh := chart_majorant (a := (65/16 : ℝ)) (rho := (15807/50000 : ℝ)) (alpha := (1140042064597/158070000000000 : ℝ)) (beta := (22643088390559/3161400000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s5_pow2,s5_corner2a]) (by linarith only [s5_pow2,s5_corner2b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, false]] hX 2 (by
        change ((1 : ℝ)*pair X 2 0) ≤ (15807/50000 : ℝ)*((-1 : ℝ)*pair X 2 2)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s4_2])
    change lpNorm p (pair X 2) ≤ ((-1 : ℝ)*pair X 2 2)+(1140042064597/158070000000000 : ℝ)*((1 : ℝ)*pair X 2 0)+(22643088390559/3161400000000000 : ℝ)*((1 : ℝ)*pair X 2 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have sp_s5_0 : ((-370868571/2000000000 : ℝ)*X 0 0+(2265993439/5000000000 : ℝ)*X 0 1+(-1254088781/2000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c302054_s5_s5_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s5_1 : ((5463221909/10000000000 : ℝ)*X 1 0+(-2805991773/10000000000 : ℝ)*X 1 1+(-37121257/80000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c302054_s5_s5_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s5_2 : ((5114771667/10000000000 : ℝ)*X 2 0+(318773677/625000000 : ℝ)*X 2 1+(167682797/625000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c302054_s5_s5_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s5_7 : ((-2172309/12500000 : ℝ)*X 0 0+(2048051213/5000000000 : ℝ)*X 0 1+(-6729910823/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c302054_s5_s5_7 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s5_8 : ((2640701653/5000000000 : ℝ)*X 1 0+(-85359411/400000000 : ℝ)*X 1 1+(-5362170001/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c302054_s5_s5_8 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s5_9 : ((4863259397/10000000000 : ℝ)*X 2 0+(5871675727/10000000000 : ℝ)*X 2 1+(994794451/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c302054_s5_s5_9 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s5_13 : ((4969208163/10000000000 : ℝ)*X 0 0+(5831362077/10000000000 : ℝ)*X 0 1+(-1904415823/10000000000 : ℝ)*X 0 2+(4969208163/10000000000 : ℝ)*X 1 0+(5831362077/10000000000 : ℝ)*X 1 1+(-1904415823/10000000000 : ℝ)*X 1 2+(4969208163/10000000000 : ℝ)*X 2 0+(5831362077/10000000000 : ℝ)*X 2 1+(-1904415823/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c302054_s5_s5_13 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s5_14 : ((-1286171691/10000000000 : ℝ)*X 0 0+(1117647631/2500000000 : ℝ)*X 0 1+(-1337137789/2000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c302054_s5_s5_14 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s5_15 : ((2463436871/5000000000 : ℝ)*X 1 0+(-255691937/1000000000 : ℝ)*X 1 1+(-5386605529/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c302054_s5_s5_15 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s5_16 : ((590040393/1000000000 : ℝ)*X 2 0+(4851038157/10000000000 : ℝ)*X 2 1+(61411037/312500000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c302054_s5_s5_16 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s5_20 : ((5808183763/10000000000 : ℝ)*X 0 0+(197141367/400000000 : ℝ)*X 0 1+(-1992126381/10000000000 : ℝ)*X 0 2+(5808183763/10000000000 : ℝ)*X 1 0+(197141367/400000000 : ℝ)*X 1 1+(-1992126381/10000000000 : ℝ)*X 1 2+(5808183763/10000000000 : ℝ)*X 2 0+(197141367/400000000 : ℝ)*X 2 1+(-1992126381/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c302054_s5_s5_20 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s5_21 : ((-547589007/5000000000 : ℝ)*X 0 0+(31930819/62500000 : ℝ)*X 0 1+(-777079243/1250000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c302054_s5_s5_21 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s5_22 : ((625104201/1000000000 : ℝ)*X 1 0+(-564445663/2500000000 : ℝ)*X 1 1+(-4237213997/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c302054_s5_s5_22 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s5_23 : ((2441994167/5000000000 : ℝ)*X 2 0+(5209272873/10000000000 : ℝ)*X 2 1+(565820957/2000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c302054_s5_s5_23 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s5_27 : ((5576604553/10000000000 : ℝ)*X 0 0+(611348553/1250000000 : ℝ)*X 0 1+(-2356306221/10000000000 : ℝ)*X 0 2+(5576604553/10000000000 : ℝ)*X 1 0+(611348553/1250000000 : ℝ)*X 1 1+(-2356306221/10000000000 : ℝ)*X 1 2+(5576604553/10000000000 : ℝ)*X 2 0+(611348553/1250000000 : ℝ)*X 2 1+(-2356306221/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c302054_s5_s5_27 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have ratio_s5_0 : (0 : ℝ) ≤ ((28767/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(28767/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (18941536879971342326281931/4084792250000000000000000000000 : ℝ) := by norm_num
    linear_combination (922499735649/1000000000000 : ℝ)*(base39) + (2005311/1000000000000 : ℝ)*(base50) + (118465942773/250000000000 : ℝ)*(base60) + (6616906629233/1000000000000 : ℝ)*(major_s5_0) + (6616906629233/1000000000000 : ℝ)*(major_s5_1) + (6616906629233/1000000000000 : ℝ)*(major_s5_2) + (14003479/1000000000000 : ℝ)*(sp_s5_0) + (8797958938019/1000000000000 : ℝ)*(sp_s5_7) + (137467618603/15625000000 : ℝ)*(sp_s5_8) + (8797960631347/1000000000000 : ℝ)*(sp_s5_9) + (2217907967163/500000000000 : ℝ)*(sp_s5_13) + (1141847/50000000000 : ℝ)*(sp_s5_14) + (34093923/500000000000 : ℝ)*(sp_s5_15) + (35147091/1000000000000 : ℝ)*(sp_s5_23) + (2217907967163/500000000000 : ℝ)*(f.failure) + (4398997889219/500000000000 : ℝ)*(f.sum) + (4779626503310392861/6127188375000000000000000000000 : ℝ)*base62 + (1684379053081273/3161400000000000000000000000 : ℝ)*base64 + (22998814213537/93030000000000000000000000 : ℝ)*base67 + (147638965163653/158070000000000000000000000 : ℝ)*base68 + (123935714780095597/141064829400000000000000000000000 : ℝ)*base71 + (268541910090133/892420000000000000000000000 : ℝ)*base73 + (845257675694371/775250000000000000000000000 : ℝ)*base74 + (673432817652041/892420000000000000000000000 : ℝ)*base76 + (5075980018876562657/8302183260000000000000000000000 : ℝ)*base78 + (5471/5000000000000000 : ℝ)*base87 + (5471/5000000000000000 : ℝ)*base89 + (5471/5000000000000000 : ℝ)*base91 + hcertificate_margin
  have ratio_s5_1 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(5987/20000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(5987/20000 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (12399456018087357118188319/816958450000000000000000000000 : ℝ) := by norm_num
    linear_combination (86471610527/100000000000 : ℝ)*(base39) + (61795644917/250000000000 : ℝ)*(base60) + (82964995763/12500000000 : ℝ)*(major_s5_0) + (82964995763/12500000000 : ℝ)*(major_s5_1) + (82964995763/12500000000 : ℝ)*(major_s5_2) + (45980879/125000000000 : ℝ)*(sp_s5_0) + (3128073/50000000000 : ℝ)*(sp_s5_2) + (128477193/500000000000 : ℝ)*(sp_s5_8) + (4412233058263/500000000000 : ℝ)*(sp_s5_14) + (4412358705517/500000000000 : ℝ)*(sp_s5_15) + (8824911803959/1000000000000 : ℝ)*(sp_s5_16) + (27804571849/6250000000 : ℝ)*(sp_s5_20) + (140401861/1000000000000 : ℝ)*(sp_s5_21) + (688401619/1000000000000 : ℝ)*(sp_s5_27) + (4449419897459/1000000000000 : ℝ)*(f.failure) + (441248718271/50000000000 : ℝ)*(f.sum) + (1453111249532820883/2450875350000000000000000000000 : ℝ)*base63 + (10494012159511/39517500000000000000000000 : ℝ)*base64 + (13126126932781/93030000000000000000000000 : ℝ)*base66 + (22161439373083/158070000000000000000000000 : ℝ)*base69 + (306209966463615367/3526620735000000000000000000000 : ℝ)*base70 + (7903584874031/446210000000000000000000000 : ℝ)*base73 + (37085498581619/155050000000000000000000000 : ℝ)*base75 + (83391262005761/446210000000000000000000000 : ℝ)*base77 + (1672211526176652971/4151091630000000000000000000000 : ℝ)*base78 + (1/1000000000000 : ℝ)*base80 + (1/1000000000000 : ℝ)*base84 + (4097/10000000000000000 : ℝ)*base86 + (4097/10000000000000000 : ℝ)*base88 + (4097/10000000000000000 : ℝ)*base90 + hcertificate_margin
  have ratio_s5_2 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-1919/10000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-1919/10000 : ℝ)*X 1 2) := by
    have hcertificate_margin : (0 : ℝ) ≤ (1132940624838072345617114748727/91133757493625000000000000000000000 : ℝ) := by norm_num
    linear_combination (1116100224133/1000000000000 : ℝ)*(base39) + (2317463/1000000000000 : ℝ)*(base40) + (2106423/500000000000 : ℝ)*(base50) + (2528010529411/500000000000 : ℝ)*(major_s5_0) + (2528010529411/500000000000 : ℝ)*(major_s5_1) + (2528010529411/500000000000 : ℝ)*(major_s5_2) + (15415229/1000000000000 : ℝ)*(sp_s5_1) + (3974281/100000000000 : ℝ)*(sp_s5_9) + (6019517/1000000000000 : ℝ)*(sp_s5_13) + (29341201/100000000000 : ℝ)*(sp_s5_20) + (420162649437/62500000000 : ℝ)*(sp_s5_21) + (6722586975763/1000000000000 : ℝ)*(sp_s5_22) + (3361281324091/500000000000 : ℝ)*(sp_s5_23) + (1694568075623/500000000000 : ℝ)*(sp_s5_27) + (3389435582773/1000000000000 : ℝ)*(f.failure) + (420162649437/62500000000 : ℝ)*(f.sum) + (3416164209169244723/12254376750000000000000000000000 : ℝ)*base62 + (596796978221261/1580700000000000000000000000 : ℝ)*base64 + (20952896213743/93030000000000000000000000 : ℝ)*base67 + (2263690685543/4939687500000000000000000 : ℝ)*base68 + (13838495016245825341/70532414700000000000000000000000 : ℝ)*base70 + (170549343734019/223105000000000000000000000 : ℝ)*base73 + (510120991969989/775250000000000000000000000 : ℝ)*base74 + (1072985556359/1784840000000000000000000 : ℝ)*base76 + (464669541367726267/2075545815000000000000000000000 : ℝ)*base79 + (4841/10000000000000000 : ℝ)*base87 + (4841/10000000000000000 : ℝ)*base89 + (4841/10000000000000000 : ℝ)*base91 + hcertificate_margin
  exact ⟨ratio_s5_0,ratio_s5_1,ratio_s5_2⟩

end HlawkaSchatten.DiagonalCutoff4

theorem solution (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (14917/10000 : ℝ) (36753/20000 : ℝ) (4769/6250 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, false]])
    (hprev4 : (0 : ℝ) ≤ ((44621/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(44621/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(9303/20000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(9303/20000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-15807/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-15807/50000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((28767/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(28767/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(5987/20000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(5987/20000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-1919/10000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-1919/10000 : ℝ)*X 1 2) := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c302054_s5 p hpa hpb X hX hprev4

#print axioms solution
