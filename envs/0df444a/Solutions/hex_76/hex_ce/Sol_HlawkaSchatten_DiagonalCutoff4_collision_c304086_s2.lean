-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c304086_s2
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T16:50:42.303221+00:00
-- url     : https://prove2.me/submissions/9d094101-ecfe-4f48-a6d3-68d3309e6a3f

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
theorem collision_support_c304086_s2_s2_1 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (3272462983/5000000000 : ℝ)*x 0 + (3160829631/10000000000 : ℝ)*x 1 + (1519188313/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (3272462983/5000000000 : ℝ)^133 ≤ (57223909698089/100000000000000 : ℝ)^101 := by
    have hnat : (3272462983 : ℕ)^133*100000000000000^101 ≤ 57223909698089^101*5000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3272462983 5000000000 57223909698089 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3160829631/10000000000 : ℝ)^133 ≤ (5486081226033/25000000000000 : ℝ)^101 := by
    have hnat : (3160829631 : ℕ)^133*25000000000000^101 ≤ 5486081226033^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3160829631 10000000000 5486081226033 25000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1519188313/5000000000 : ℝ)^133 ≤ (20831765386821/100000000000000 : ℝ)^101 := by
    have hnat : (1519188313 : ℕ)^133*100000000000000^101 ≤ 20831765386821^101*5000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1519188313 5000000000 20831765386821 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(3272462983/5000000000 : ℝ), (3160829631/10000000000 : ℝ), (1519188313/5000000000 : ℝ)] ![(57223909698089/100000000000000 : ℝ), (5486081226033/25000000000000 : ℝ), (20831765386821/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(3272462983/5000000000 : ℝ)|^133 ≤ (57223909698089/100000000000000 : ℝ)^101
        have hw : |(3272462983/5000000000 : ℝ)|=(3272462983/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3160829631/10000000000 : ℝ)|^133 ≤ (5486081226033/25000000000000 : ℝ)^101
        have hw : |(3160829631/10000000000 : ℝ)|=(3160829631/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1519188313/5000000000 : ℝ)|^133 ≤ (20831765386821/100000000000000 : ℝ)^101
        have hw : |(1519188313/5000000000 : ℝ)|=(1519188313/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304086_s2_s2_2 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (6265704333/10000000000 : ℝ)*x 0 + (-1695424169/5000000000 : ℝ)*x 1 + (-1577873881/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (6265704333/10000000000 : ℝ)^133 ≤ (27015532525373/50000000000000 : ℝ)^101 := by
    have hnat : (6265704333 : ℕ)^133*50000000000000^101 ≤ 27015532525373^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6265704333 10000000000 27015532525373 50000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1695424169/5000000000 : ℝ)^133 ≤ (12035528865743/50000000000000 : ℝ)^101 := by
    have hnat : (1695424169 : ℕ)^133*50000000000000^101 ≤ 12035528865743^101*5000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1695424169 5000000000 12035528865743 50000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1577873881/5000000000 : ℝ)^133 ≤ (21897877205333/100000000000000 : ℝ)^101 := by
    have hnat : (1577873881 : ℕ)^133*100000000000000^101 ≤ 21897877205333^101*5000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1577873881 5000000000 21897877205333 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(6265704333/10000000000 : ℝ), (-1695424169/5000000000 : ℝ), (-1577873881/5000000000 : ℝ)] ![(27015532525373/50000000000000 : ℝ), (12035528865743/50000000000000 : ℝ), (21897877205333/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(6265704333/10000000000 : ℝ)|^133 ≤ (27015532525373/50000000000000 : ℝ)^101
        have hw : |(6265704333/10000000000 : ℝ)|=(6265704333/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1695424169/5000000000 : ℝ)|^133 ≤ (12035528865743/50000000000000 : ℝ)^101
        have hw : |(-1695424169/5000000000 : ℝ)|=(1695424169/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1577873881/5000000000 : ℝ)|^133 ≤ (21897877205333/100000000000000 : ℝ)^101
        have hw : |(-1577873881/5000000000 : ℝ)|=(1577873881/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304086_s2_s2_6 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (89490241/250000000 : ℝ)*x 0 + (-270208309/1000000000 : ℝ)*x 1 + (6464422223/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (89490241/250000000 : ℝ)^133 ≤ (12925479920973/50000000000000 : ℝ)^101 := by
    have hnat : (89490241 : ℕ)^133*50000000000000^101 ≤ 12925479920973^101*250000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      89490241 250000000 12925479920973 50000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (270208309/1000000000 : ℝ)^133 ≤ (17850189953951/100000000000000 : ℝ)^101 := by
    have hnat : (270208309 : ℕ)^133*100000000000000^101 ≤ 17850189953951^101*1000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      270208309 1000000000 17850189953951 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (6464422223/10000000000 : ℝ)^133 ≤ (5629885018319/10000000000000 : ℝ)^101 := by
    have hnat : (6464422223 : ℕ)^133*10000000000000^101 ≤ 5629885018319^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6464422223 10000000000 5629885018319 10000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(89490241/250000000 : ℝ), (-270208309/1000000000 : ℝ), (6464422223/10000000000 : ℝ)] ![(12925479920973/50000000000000 : ℝ), (17850189953951/100000000000000 : ℝ), (5629885018319/10000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(89490241/250000000 : ℝ)|^133 ≤ (12925479920973/50000000000000 : ℝ)^101
        have hw : |(89490241/250000000 : ℝ)|=(89490241/250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-270208309/1000000000 : ℝ)|^133 ≤ (17850189953951/100000000000000 : ℝ)^101
        have hw : |(-270208309/1000000000 : ℝ)|=(270208309/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(6464422223/10000000000 : ℝ)|^133 ≤ (5629885018319/10000000000000 : ℝ)^101
        have hw : |(6464422223/10000000000 : ℝ)|=(6464422223/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304086_s2_s2_7 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (10895573/1250000000 : ℝ)*x 0 + (-8237143027/10000000000 : ℝ)*x 1 + (400548757/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (10895573/1250000000 : ℝ)^133 ≤ (24248481647/12500000000000 : ℝ)^101 := by
    have hnat : (10895573 : ℕ)^133*12500000000000^101 ≤ 24248481647^101*1250000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      10895573 1250000000 24248481647 12500000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (8237143027/10000000000 : ℝ)^133 ≤ (77462581774109/100000000000000 : ℝ)^101 := by
    have hnat : (8237143027 : ℕ)^133*100000000000000^101 ≤ 77462581774109^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      8237143027 10000000000 77462581774109 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (400548757/1250000000 : ℝ)^133 ≤ (4468686072969/20000000000000 : ℝ)^101 := by
    have hnat : (400548757 : ℕ)^133*20000000000000^101 ≤ 4468686072969^101*1250000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      400548757 1250000000 4468686072969 20000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(10895573/1250000000 : ℝ), (-8237143027/10000000000 : ℝ), (400548757/1250000000 : ℝ)] ![(24248481647/12500000000000 : ℝ), (77462581774109/100000000000000 : ℝ), (4468686072969/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(10895573/1250000000 : ℝ)|^133 ≤ (24248481647/12500000000000 : ℝ)^101
        have hw : |(10895573/1250000000 : ℝ)|=(10895573/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-8237143027/10000000000 : ℝ)|^133 ≤ (77462581774109/100000000000000 : ℝ)^101
        have hw : |(-8237143027/10000000000 : ℝ)|=(8237143027/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(400548757/1250000000 : ℝ)|^133 ≤ (4468686072969/20000000000000 : ℝ)^101
        have hw : |(400548757/1250000000 : ℝ)|=(400548757/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304086_s2_s2_8 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (4006848517/10000000000 : ℝ)*x 0 + (6277646449/10000000000 : ℝ)*x 1 + (617063429/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4006848517/10000000000 : ℝ)^133 ≤ (14994372992277/50000000000000 : ℝ)^101 := by
    have hnat : (4006848517 : ℕ)^133*50000000000000^101 ≤ 14994372992277^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4006848517 10000000000 14994372992277 50000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (6277646449/10000000000 : ℝ)^133 ≤ (5416671393767/10000000000000 : ℝ)^101 := by
    have hnat : (6277646449 : ℕ)^133*10000000000000^101 ≤ 5416671393767^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6277646449 10000000000 5416671393767 10000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (617063429/2500000000 : ℝ)^133 ≤ (15844540064281/100000000000000 : ℝ)^101 := by
    have hnat : (617063429 : ℕ)^133*100000000000000^101 ≤ 15844540064281^101*2500000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      617063429 2500000000 15844540064281 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4006848517/10000000000 : ℝ), (6277646449/10000000000 : ℝ), (617063429/2500000000 : ℝ)] ![(14994372992277/50000000000000 : ℝ), (5416671393767/10000000000000 : ℝ), (15844540064281/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4006848517/10000000000 : ℝ)|^133 ≤ (14994372992277/50000000000000 : ℝ)^101
        have hw : |(4006848517/10000000000 : ℝ)|=(4006848517/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(6277646449/10000000000 : ℝ)|^133 ≤ (5416671393767/10000000000000 : ℝ)^101
        have hw : |(6277646449/10000000000 : ℝ)|=(6277646449/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(617063429/2500000000 : ℝ)|^133 ≤ (15844540064281/100000000000000 : ℝ)^101
        have hw : |(617063429/2500000000 : ℝ)|=(617063429/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304086_s2_s2_9 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (8602618641/10000000000 : ℝ)*x 0 + (-813619239/10000000000 : ℝ)*x 1 + (-1141981563/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (8602618641/10000000000 : ℝ)^133 ≤ (10252496016441/12500000000000 : ℝ)^101 := by
    have hnat : (8602618641 : ℕ)^133*12500000000000^101 ≤ 10252496016441^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      8602618641 10000000000 10252496016441 12500000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (813619239/10000000000 : ℝ)^133 ≤ (918645889181/25000000000000 : ℝ)^101 := by
    have hnat : (813619239 : ℕ)^133*25000000000000^101 ≤ 918645889181^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      813619239 10000000000 918645889181 25000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1141981563/5000000000 : ℝ)^133 ≤ (14305448307997/100000000000000 : ℝ)^101 := by
    have hnat : (1141981563 : ℕ)^133*100000000000000^101 ≤ 14305448307997^101*5000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1141981563 5000000000 14305448307997 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(8602618641/10000000000 : ℝ), (-813619239/10000000000 : ℝ), (-1141981563/5000000000 : ℝ)] ![(10252496016441/12500000000000 : ℝ), (918645889181/25000000000000 : ℝ), (14305448307997/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(8602618641/10000000000 : ℝ)|^133 ≤ (10252496016441/12500000000000 : ℝ)^101
        have hw : |(8602618641/10000000000 : ℝ)|=(8602618641/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-813619239/10000000000 : ℝ)|^133 ≤ (918645889181/25000000000000 : ℝ)^101
        have hw : |(-813619239/10000000000 : ℝ)|=(813619239/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1141981563/5000000000 : ℝ)|^133 ≤ (14305448307997/100000000000000 : ℝ)^101
        have hw : |(-1141981563/5000000000 : ℝ)|=(1141981563/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304086_s2_s2_13 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (1739249473/5000000000 : ℝ)*x 0 + (-346755437/2500000000 : ℝ)*x 1 + (371760821/500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1739249473/5000000000 : ℝ)^133 ≤ (24893748196571/100000000000000 : ℝ)^101 := by
    have hnat : (1739249473 : ℕ)^133*100000000000000^101 ≤ 24893748196571^101*5000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1739249473 5000000000 24893748196571 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (346755437/2500000000 : ℝ)^133 ≤ (927209947671/12500000000000 : ℝ)^101 := by
    have hnat : (346755437 : ℕ)^133*12500000000000^101 ≤ 927209947671^101*2500000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      346755437 2500000000 927209947671 12500000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (371760821/500000000 : ℝ)^133 ≤ (67688572210533/100000000000000 : ℝ)^101 := by
    have hnat : (371760821 : ℕ)^133*100000000000000^101 ≤ 67688572210533^101*500000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      371760821 500000000 67688572210533 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1739249473/5000000000 : ℝ), (-346755437/2500000000 : ℝ), (371760821/500000000 : ℝ)] ![(24893748196571/100000000000000 : ℝ), (927209947671/12500000000000 : ℝ), (67688572210533/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1739249473/5000000000 : ℝ)|^133 ≤ (24893748196571/100000000000000 : ℝ)^101
        have hw : |(1739249473/5000000000 : ℝ)|=(1739249473/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-346755437/2500000000 : ℝ)|^133 ≤ (927209947671/12500000000000 : ℝ)^101
        have hw : |(-346755437/2500000000 : ℝ)|=(346755437/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(371760821/500000000 : ℝ)|^133 ≤ (67688572210533/100000000000000 : ℝ)^101
        have hw : |(371760821/500000000 : ℝ)|=(371760821/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304086_s2_s2_14 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (-415393/10000000000 : ℝ)*x 0 + (-4188184021/10000000000 : ℝ)*x 1 + (7478773101/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (415393/10000000000 : ℝ)^133 ≤ (10620091/6250000000000 : ℝ)^101 := by
    have hnat : (415393 : ℕ)^133*6250000000000^101 ≤ 10620091^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      415393 10000000000 10620091 6250000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4188184021/10000000000 : ℝ)^133 ≤ (127154440359/400000000000 : ℝ)^101 := by
    have hnat : (4188184021 : ℕ)^133*400000000000^101 ≤ 127154440359^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4188184021 10000000000 127154440359 400000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (7478773101/10000000000 : ℝ)^133 ≤ (68211219977417/100000000000000 : ℝ)^101 := by
    have hnat : (7478773101 : ℕ)^133*100000000000000^101 ≤ 68211219977417^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      7478773101 10000000000 68211219977417 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-415393/10000000000 : ℝ), (-4188184021/10000000000 : ℝ), (7478773101/10000000000 : ℝ)] ![(10620091/6250000000000 : ℝ), (127154440359/400000000000 : ℝ), (68211219977417/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-415393/10000000000 : ℝ)|^133 ≤ (10620091/6250000000000 : ℝ)^101
        have hw : |(-415393/10000000000 : ℝ)|=(415393/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-4188184021/10000000000 : ℝ)|^133 ≤ (127154440359/400000000000 : ℝ)^101
        have hw : |(-4188184021/10000000000 : ℝ)|=(4188184021/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(7478773101/10000000000 : ℝ)|^133 ≤ (68211219977417/100000000000000 : ℝ)^101
        have hw : |(7478773101/10000000000 : ℝ)|=(7478773101/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304086_s2_s2_15 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (351094981/400000000 : ℝ)*x 0 + (1867237241/10000000000 : ℝ)*x 1 + (498851163/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (351094981/400000000 : ℝ)^133 ≤ (84221069123207/100000000000000 : ℝ)^101 := by
    have hnat : (351094981 : ℕ)^133*100000000000000^101 ≤ 84221069123207^101*400000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      351094981 400000000 84221069123207 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1867237241/10000000000 : ℝ)^133 ≤ (10972167063773/100000000000000 : ℝ)^101 := by
    have hnat : (1867237241 : ℕ)^133*100000000000000^101 ≤ 10972167063773^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1867237241 10000000000 10972167063773 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (498851163/5000000000 : ℝ)^133 ≤ (1201690950097/25000000000000 : ℝ)^101 := by
    have hnat : (498851163 : ℕ)^133*25000000000000^101 ≤ 1201690950097^101*5000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      498851163 5000000000 1201690950097 25000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(351094981/400000000 : ℝ), (1867237241/10000000000 : ℝ), (498851163/5000000000 : ℝ)] ![(84221069123207/100000000000000 : ℝ), (10972167063773/100000000000000 : ℝ), (1201690950097/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(351094981/400000000 : ℝ)|^133 ≤ (84221069123207/100000000000000 : ℝ)^101
        have hw : |(351094981/400000000 : ℝ)|=(351094981/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1867237241/10000000000 : ℝ)|^133 ≤ (10972167063773/100000000000000 : ℝ)^101
        have hw : |(1867237241/10000000000 : ℝ)|=(1867237241/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(498851163/5000000000 : ℝ)|^133 ≤ (1201690950097/25000000000000 : ℝ)^101
        have hw : |(498851163/5000000000 : ℝ)|=(498851163/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304086_s2_s2_16 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (8385264759/10000000000 : ℝ)*x 0 + (-990138589/5000000000 : ℝ)*x 1 + (-1585046677/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (8385264759/10000000000 : ℝ)^133 ≤ (39651030303249/50000000000000 : ℝ)^101 := by
    have hnat : (8385264759 : ℕ)^133*50000000000000^101 ≤ 39651030303249^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      8385264759 10000000000 39651030303249 50000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (990138589/5000000000 : ℝ)^133 ≤ (11855134667749/100000000000000 : ℝ)^101 := by
    have hnat : (990138589 : ℕ)^133*100000000000000^101 ≤ 11855134667749^101*5000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      990138589 5000000000 11855134667749 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1585046677/10000000000 : ℝ)^133 ≤ (8842804714909/100000000000000 : ℝ)^101 := by
    have hnat : (1585046677 : ℕ)^133*100000000000000^101 ≤ 8842804714909^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1585046677 10000000000 8842804714909 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(8385264759/10000000000 : ℝ), (-990138589/5000000000 : ℝ), (-1585046677/10000000000 : ℝ)] ![(39651030303249/50000000000000 : ℝ), (11855134667749/100000000000000 : ℝ), (8842804714909/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(8385264759/10000000000 : ℝ)|^133 ≤ (39651030303249/50000000000000 : ℝ)^101
        have hw : |(8385264759/10000000000 : ℝ)|=(8385264759/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-990138589/5000000000 : ℝ)|^133 ≤ (11855134667749/100000000000000 : ℝ)^101
        have hw : |(-990138589/5000000000 : ℝ)|=(990138589/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1585046677/10000000000 : ℝ)|^133 ≤ (8842804714909/100000000000000 : ℝ)^101
        have hw : |(-1585046677/10000000000 : ℝ)|=(1585046677/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304086_s2_s2_20 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (68329057/312500000 : ℝ)*x 0 + (-700896743/5000000000 : ℝ)*x 1 + (8358652297/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (68329057/312500000 : ℝ)^133 ≤ (13507314104807/100000000000000 : ℝ)^101 := by
    have hnat : (68329057 : ℕ)^133*100000000000000^101 ≤ 13507314104807^101*312500000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      68329057 312500000 13507314104807 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (700896743/5000000000 : ℝ)^133 ≤ (7521881805069/100000000000000 : ℝ)^101 := by
    have hnat : (700896743 : ℕ)^133*100000000000000^101 ≤ 7521881805069^101*5000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      700896743 5000000000 7521881805069 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (8358652297/10000000000 : ℝ)^133 ≤ (39485402036767/50000000000000 : ℝ)^101 := by
    have hnat : (8358652297 : ℕ)^133*50000000000000^101 ≤ 39485402036767^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      8358652297 10000000000 39485402036767 50000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(68329057/312500000 : ℝ), (-700896743/5000000000 : ℝ), (8358652297/10000000000 : ℝ)] ![(13507314104807/100000000000000 : ℝ), (7521881805069/100000000000000 : ℝ), (39485402036767/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(68329057/312500000 : ℝ)|^133 ≤ (13507314104807/100000000000000 : ℝ)^101
        have hw : |(68329057/312500000 : ℝ)|=(68329057/312500000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-700896743/5000000000 : ℝ)|^133 ≤ (7521881805069/100000000000000 : ℝ)^101
        have hw : |(-700896743/5000000000 : ℝ)|=(700896743/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(8358652297/10000000000 : ℝ)|^133 ≤ (39485402036767/50000000000000 : ℝ)^101
        have hw : |(8358652297/10000000000 : ℝ)|=(8358652297/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304086_s2_s2_21 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (41934423/10000000000 : ℝ)*x 0 + (-8346617423/10000000000 : ℝ)*x 1 + (3068578781/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (41934423/10000000000 : ℝ)^133 ≤ (14803204257/20000000000000 : ℝ)^101 := by
    have hnat : (41934423 : ℕ)^133*20000000000000^101 ≤ 14803204257^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      41934423 10000000000 14803204257 20000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (8346617423/10000000000 : ℝ)^133 ≤ (78821110549131/100000000000000 : ℝ)^101 := by
    have hnat : (8346617423 : ℕ)^133*100000000000000^101 ≤ 78821110549131^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      8346617423 10000000000 78821110549131 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3068578781/10000000000 : ℝ)^133 ≤ (5276218354353/25000000000000 : ℝ)^101 := by
    have hnat : (3068578781 : ℕ)^133*25000000000000^101 ≤ 5276218354353^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3068578781 10000000000 5276218354353 25000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(41934423/10000000000 : ℝ), (-8346617423/10000000000 : ℝ), (3068578781/10000000000 : ℝ)] ![(14803204257/20000000000000 : ℝ), (78821110549131/100000000000000 : ℝ), (5276218354353/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(41934423/10000000000 : ℝ)|^133 ≤ (14803204257/20000000000000 : ℝ)^101
        have hw : |(41934423/10000000000 : ℝ)|=(41934423/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-8346617423/10000000000 : ℝ)|^133 ≤ (78821110549131/100000000000000 : ℝ)^101
        have hw : |(-8346617423/10000000000 : ℝ)|=(8346617423/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(3068578781/10000000000 : ℝ)|^133 ≤ (5276218354353/25000000000000 : ℝ)^101
        have hw : |(3068578781/10000000000 : ℝ)|=(3068578781/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304086_s2_s2_22 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (8676684573/10000000000 : ℝ)*x 0 + (1510838919/10000000000 : ℝ)*x 1 + (39300179/250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (8676684573/10000000000 : ℝ)^133 ≤ (20737784259211/25000000000000 : ℝ)^101 := by
    have hnat : (8676684573 : ℕ)^133*25000000000000^101 ≤ 20737784259211^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      8676684573 10000000000 20737784259211 25000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1510838919/10000000000 : ℝ)^133 ≤ (1660345496807/20000000000000 : ℝ)^101 := by
    have hnat : (1510838919 : ℕ)^133*20000000000000^101 ≤ 1660345496807^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1510838919 10000000000 1660345496807 20000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (39300179/250000000 : ℝ)^133 ≤ (4373567736341/50000000000000 : ℝ)^101 := by
    have hnat : (39300179 : ℕ)^133*50000000000000^101 ≤ 4373567736341^101*250000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      39300179 250000000 4373567736341 50000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(8676684573/10000000000 : ℝ), (1510838919/10000000000 : ℝ), (39300179/250000000 : ℝ)] ![(20737784259211/25000000000000 : ℝ), (1660345496807/20000000000000 : ℝ), (4373567736341/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(8676684573/10000000000 : ℝ)|^133 ≤ (20737784259211/25000000000000 : ℝ)^101
        have hw : |(8676684573/10000000000 : ℝ)|=(8676684573/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1510838919/10000000000 : ℝ)|^133 ≤ (1660345496807/20000000000000 : ℝ)^101
        have hw : |(1510838919/10000000000 : ℝ)|=(1510838919/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(39300179/250000000 : ℝ)|^133 ≤ (4373567736341/50000000000000 : ℝ)^101
        have hw : |(39300179/250000000 : ℝ)|=(39300179/250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304086_s2_s2_23 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (1181520023/2500000000 : ℝ)*x 0 + (-787216767/2000000000 : ℝ)*x 1 + (-217598039/500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1181520023/2500000000 : ℝ)^133 ≤ (2329446406241/6250000000000 : ℝ)^101 := by
    have hnat : (1181520023 : ℕ)^133*6250000000000^101 ≤ 2329446406241^101*2500000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1181520023 2500000000 2329446406241 6250000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (787216767/2000000000 : ℝ)^133 ≤ (29293272604601/100000000000000 : ℝ)^101 := by
    have hnat : (787216767 : ℕ)^133*100000000000000^101 ≤ 29293272604601^101*2000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      787216767 2000000000 29293272604601 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (217598039/500000000 : ℝ)^133 ≤ (16717792440721/50000000000000 : ℝ)^101 := by
    have hnat : (217598039 : ℕ)^133*50000000000000^101 ≤ 16717792440721^101*500000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      217598039 500000000 16717792440721 50000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1181520023/2500000000 : ℝ), (-787216767/2000000000 : ℝ), (-217598039/500000000 : ℝ)] ![(2329446406241/6250000000000 : ℝ), (29293272604601/100000000000000 : ℝ), (16717792440721/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1181520023/2500000000 : ℝ)|^133 ≤ (2329446406241/6250000000000 : ℝ)^101
        have hw : |(1181520023/2500000000 : ℝ)|=(1181520023/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-787216767/2000000000 : ℝ)|^133 ≤ (29293272604601/100000000000000 : ℝ)^101
        have hw : |(-787216767/2000000000 : ℝ)|=(787216767/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-217598039/500000000 : ℝ)|^133 ≤ (16717792440721/50000000000000 : ℝ)^101
        have hw : |(-217598039/500000000 : ℝ)|=(217598039/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304086_s2_s2_27 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (1460747799/2000000000 : ℝ)*x 0 + (-34412899/312500000 : ℝ)*x 1 + (3845537519/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1460747799/2000000000 : ℝ)^133 ≤ (33058417455351/50000000000000 : ℝ)^101 := by
    have hnat : (1460747799 : ℕ)^133*50000000000000^101 ≤ 33058417455351^101*2000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1460747799 2000000000 33058417455351 50000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (34412899/312500000 : ℝ)^133 ≤ (1094802260713/20000000000000 : ℝ)^101 := by
    have hnat : (34412899 : ℕ)^133*20000000000000^101 ≤ 1094802260713^101*312500000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      34412899 312500000 1094802260713 20000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3845537519/10000000000 : ℝ)^133 ≤ (28409153763903/100000000000000 : ℝ)^101 := by
    have hnat : (3845537519 : ℕ)^133*100000000000000^101 ≤ 28409153763903^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3845537519 10000000000 28409153763903 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1460747799/2000000000 : ℝ), (-34412899/312500000 : ℝ), (3845537519/10000000000 : ℝ)] ![(33058417455351/50000000000000 : ℝ), (1094802260713/20000000000000 : ℝ), (28409153763903/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1460747799/2000000000 : ℝ)|^133 ≤ (33058417455351/50000000000000 : ℝ)^101
        have hw : |(1460747799/2000000000 : ℝ)|=(1460747799/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-34412899/312500000 : ℝ)|^133 ≤ (1094802260713/20000000000000 : ℝ)^101
        have hw : |(-34412899/312500000 : ℝ)|=(34412899/312500000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(3845537519/10000000000 : ℝ)|^133 ≤ (28409153763903/100000000000000 : ℝ)^101
        have hw : |(3845537519/10000000000 : ℝ)|=(3845537519/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_c304086_s2 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (18959/12500 : ℝ) (187821/100000 : ℝ) (76617/100000 : ℝ) X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![true, false, true], ![true, false, true]])
    (hprev1 : (0 : ℝ) ≤ ((17147/20000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(17147/20000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-93473/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(-93473/100000 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(91621/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(91621/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((37107/50000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(37107/50000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-8753/10000 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(-8753/10000 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(85659/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(85659/100000 : ℝ)*X 1 2) := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : RawLinearData _ _ X N P T := raw_linear_data (by linarith : (1 : ℝ) ≤ p) X hX.raw
  have bounds := raw_linear_data_bounds f (by norm_num)
  have main0 : (76617/100000 : ℝ)*P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.main 0
    change (76617/100000 : ℝ)*P 0 ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order0 : 0 ≤ ((1 : ℝ)*(X 1 2+X 2 2)) ∧ ((1 : ℝ)*(X 1 2+X 2 2)) ≤ ((1 : ℝ)*(X 1 1+X 2 1)) ∧ ((1 : ℝ)*(X 1 1+X 2 1)) ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.ordered 0
    change 0 ≤ ((1 : ℝ)*pair X 0 2) ∧ ((1 : ℝ)*pair X 0 2) ≤ ((1 : ℝ)*pair X 0 1) ∧ ((1 : ℝ)*pair X 0 1) ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main1 : (76617/100000 : ℝ)*P 1 ≤ ((-1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.main 1
    change (76617/100000 : ℝ)*P 1 ≤ ((-1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order1 : 0 ≤ ((1 : ℝ)*(X 0 0+X 2 0)) ∧ ((1 : ℝ)*(X 0 0+X 2 0)) ≤ ((1 : ℝ)*(X 0 2+X 2 2)) ∧ ((1 : ℝ)*(X 0 2+X 2 2)) ≤ ((-1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.ordered 1
    change 0 ≤ ((1 : ℝ)*pair X 1 0) ∧ ((1 : ℝ)*pair X 1 0) ≤ ((1 : ℝ)*pair X 1 2) ∧ ((1 : ℝ)*pair X 1 2) ≤ ((-1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main2 : (76617/100000 : ℝ)*P 2 ≤ ((1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.main 2
    change (76617/100000 : ℝ)*P 2 ≤ ((1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order2 : 0 ≤ ((-1 : ℝ)*(X 0 1+X 1 1)) ∧ ((-1 : ℝ)*(X 0 1+X 1 1)) ≤ ((1 : ℝ)*(X 0 0+X 1 0)) ∧ ((1 : ℝ)*(X 0 0+X 1 0)) ≤ ((1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.ordered 2
    change 0 ≤ ((-1 : ℝ)*pair X 2 1) ∧ ((-1 : ℝ)*pair X 2 1) ≤ ((1 : ℝ)*pair X 2 0) ∧ ((1 : ℝ)*pair X 2 0) ≤ ((1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have base7 : ((1 : ℝ)*T) ≤ (187821/100000 : ℝ) := by
    linarith only [f.Tcap]
  have base15 : ((1 : ℝ)*X 1 0+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    linarith only [(f.coord 1 0).2]
  have base33 : ((-1 : ℝ)*N 1+(-1 : ℝ)*N 2+(1 : ℝ)*P 0) ≤ (0 : ℝ) := by
    linarith only [f.Ptriangle 0,f.sum]
  have base40 : ((-1 : ℝ)*X 1 1+(1 : ℝ)*X 1 2+(-1 : ℝ)*X 2 1+(1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order0.2.1]
  have base43 : ((-1 : ℝ)*N 0+(-1 : ℝ)*N 2+(1 : ℝ)*P 1) ≤ (0 : ℝ) := by
    linarith only [f.Ptriangle 1,f.sum]
  have base50 : ((1 : ℝ)*X 0 0+(-1 : ℝ)*X 0 2+(1 : ℝ)*X 2 0+(-1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order1.2.1]
  have base54 : ((-1 : ℝ)*N 2+(1 : ℝ)*P 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    linarith only [f.Ptotal 2]
  have base60 : ((-1 : ℝ)*X 0 0+(-1 : ℝ)*X 0 1+(-1 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1) ≤ (0 : ℝ) := by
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
  have s2_pow0 : (17147/20000 : ℝ) ^ (33/8 : ℝ) ≤ (53000184054066347601/100000000000000000000 : ℝ) := by
    have hpowers : (17147/20000 : ℝ)^33 ≤ (53000184054066347601/100000000000000000000 : ℝ)^8 := by
      have hnat : (17147 : ℕ)^33*100000000000000000000^8 ≤ 53000184054066347601^8*20000^33 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        17147 20000 53000184054066347601 100000000000000000000 33 8 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (17147/20000 : ℝ)) (X := (53000184054066347601/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have s2_corner0a : (153000184054066347601/100000000000000000000 : ℝ) ≤ (1108597275294777/1000000000000000 : ℝ) ^ (33/8 : ℝ) := by
    have hpowers : (153000184054066347601/100000000000000000000 : ℝ)^8 ≤ (1108597275294777/1000000000000000 : ℝ)^33 := by
      have hnat : (153000184054066347601 : ℕ)^8*1000000000000000^33 ≤ 1108597275294777^33*100000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        153000184054066347601 100000000000000000000 1108597275294777 1000000000000000 8 33 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (1108597275294777/1000000000000000 : ℝ)) (X := (153000184054066347601/100000000000000000000 : ℝ)) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have s2_corner0b : (103000184054066347601/50000000000000000000 : ℝ) ≤ (2382973467861149/2000000000000000 : ℝ) ^ (33/8 : ℝ) := by
    have hpowers : (103000184054066347601/50000000000000000000 : ℝ)^8 ≤ (2382973467861149/2000000000000000 : ℝ)^33 := by
      have hnat : (103000184054066347601 : ℕ)^8*2000000000000000^33 ≤ 2382973467861149^33*50000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        103000184054066347601 50000000000000000000 2382973467861149 2000000000000000 8 33 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2382973467861149/2000000000000000 : ℝ)) (X := (103000184054066347601/50000000000000000000 : ℝ)) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have major_s2_0 : P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0))+(108597275294777/857350000000000 : ℝ)*((1 : ℝ)*(X 1 1+X 2 1))+(33155783454319/342940000000000 : ℝ)*((1 : ℝ)*(X 1 2+X 2 2)) := by
    have hh := chart_majorant (a := (33/8 : ℝ)) (rho := (17147/20000 : ℝ)) (alpha := (108597275294777/857350000000000 : ℝ)) (beta := (33155783454319/342940000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s2_pow0,s2_corner0a]) (by linarith only [s2_pow0,s2_corner0b])
      X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![true, false, true], ![true, false, true]] hX 0 (by
        change ((1 : ℝ)*pair X 0 1) ≤ (17147/20000 : ℝ)*((1 : ℝ)*pair X 0 0)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s1_0])
    change lpNorm p (pair X 0) ≤ ((1 : ℝ)*pair X 0 0)+(108597275294777/857350000000000 : ℝ)*((1 : ℝ)*pair X 0 1)+(33155783454319/342940000000000 : ℝ)*((1 : ℝ)*pair X 0 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s2_pow1 : (93473/100000 : ℝ) ^ (33/8 : ℝ) ≤ (75697319099229242177/100000000000000000000 : ℝ) := by
    have hpowers : (93473/100000 : ℝ)^33 ≤ (75697319099229242177/100000000000000000000 : ℝ)^8 := by
      have hnat : (93473 : ℕ)^33*100000000000000000000^8 ≤ 75697319099229242177^8*100000^33 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        93473 100000 75697319099229242177 100000000000000000000 33 8 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (93473/100000 : ℝ)) (X := (75697319099229242177/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have s2_corner1a : (175697319099229242177/100000000000000000000 : ℝ) ≤ (143300272213647/125000000000000 : ℝ) ^ (33/8 : ℝ) := by
    have hpowers : (175697319099229242177/100000000000000000000 : ℝ)^8 ≤ (143300272213647/125000000000000 : ℝ)^33 := by
      have hnat : (175697319099229242177 : ℕ)^8*125000000000000^33 ≤ 143300272213647^33*100000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        175697319099229242177 100000000000000000000 143300272213647 125000000000000 8 33 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (143300272213647/125000000000000 : ℝ)) (X := (175697319099229242177/100000000000000000000 : ℝ)) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have s2_corner1b : (125697319099229242177/50000000000000000000 : ℝ) ≤ (12504202624502131/10000000000000000 : ℝ) ^ (33/8 : ℝ) := by
    have hpowers : (125697319099229242177/50000000000000000000 : ℝ)^8 ≤ (12504202624502131/10000000000000000 : ℝ)^33 := by
      have hnat : (125697319099229242177 : ℕ)^8*10000000000000000^33 ≤ 12504202624502131^33*50000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        125697319099229242177 50000000000000000000 12504202624502131 10000000000000000 8 33 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (12504202624502131/10000000000000000 : ℝ)) (X := (125697319099229242177/50000000000000000000 : ℝ)) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have major_s2_1 : P 1 ≤ ((-1 : ℝ)*(X 0 1+X 2 1))+(18300272213647/116841250000000 : ℝ)*((1 : ℝ)*(X 0 2+X 2 2))+(1040180847410371/9347300000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 2 0)) := by
    have hh := chart_majorant (a := (33/8 : ℝ)) (rho := (93473/100000 : ℝ)) (alpha := (18300272213647/116841250000000 : ℝ)) (beta := (1040180847410371/9347300000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s2_pow1,s2_corner1a]) (by linarith only [s2_pow1,s2_corner1b])
      X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![true, false, true], ![true, false, true]] hX 1 (by
        change ((1 : ℝ)*pair X 1 2) ≤ (93473/100000 : ℝ)*((-1 : ℝ)*pair X 1 1)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s1_1])
    change lpNorm p (pair X 1) ≤ ((-1 : ℝ)*pair X 1 1)+(18300272213647/116841250000000 : ℝ)*((1 : ℝ)*pair X 1 2)+(1040180847410371/9347300000000000 : ℝ)*((1 : ℝ)*pair X 1 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s2_pow2 : (91621/100000 : ℝ) ^ (33/8 : ℝ) ≤ (2787978884011920567/4000000000000000000 : ℝ) := by
    have hpowers : (91621/100000 : ℝ)^33 ≤ (2787978884011920567/4000000000000000000 : ℝ)^8 := by
      have hnat : (91621 : ℕ)^33*4000000000000000000^8 ≤ 2787978884011920567^8*100000^33 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        91621 100000 2787978884011920567 4000000000000000000 33 8 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (91621/100000 : ℝ)) (X := (2787978884011920567/4000000000000000000 : ℝ)) (by norm_num) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have s2_corner2a : (6787978884011920567/4000000000000000000 : ℝ) ≤ (11367896715746399/10000000000000000 : ℝ) ^ (33/8 : ℝ) := by
    have hpowers : (6787978884011920567/4000000000000000000 : ℝ)^8 ≤ (11367896715746399/10000000000000000 : ℝ)^33 := by
      have hnat : (6787978884011920567 : ℕ)^8*10000000000000000^33 ≤ 11367896715746399^33*4000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        6787978884011920567 4000000000000000000 11367896715746399 10000000000000000 8 33 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (11367896715746399/10000000000000000 : ℝ)) (X := (6787978884011920567/4000000000000000000 : ℝ)) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have s2_corner2b : (4787978884011920567/2000000000000000000 : ℝ) ≤ (2471373669115751/2000000000000000 : ℝ) ^ (33/8 : ℝ) := by
    have hpowers : (4787978884011920567/2000000000000000000 : ℝ)^8 ≤ (2471373669115751/2000000000000000 : ℝ)^33 := by
      have hnat : (4787978884011920567 : ℕ)^8*2000000000000000^33 ≤ 2471373669115751^33*2000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        4787978884011920567 2000000000000000000 2471373669115751 2000000000000000 8 33 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2471373669115751/2000000000000000 : ℝ)) (X := (4787978884011920567/2000000000000000000 : ℝ)) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have major_s2_2 : P 2 ≤ ((1 : ℝ)*(X 0 2+X 1 2))+(1367896715746399/9162100000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 1 0))+(247242907458089/2290525000000000 : ℝ)*((-1 : ℝ)*(X 0 1+X 1 1)) := by
    have hh := chart_majorant (a := (33/8 : ℝ)) (rho := (91621/100000 : ℝ)) (alpha := (1367896715746399/9162100000000000 : ℝ)) (beta := (247242907458089/2290525000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s2_pow2,s2_corner2a]) (by linarith only [s2_pow2,s2_corner2b])
      X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![true, false, true], ![true, false, true]] hX 2 (by
        change ((1 : ℝ)*pair X 2 0) ≤ (91621/100000 : ℝ)*((1 : ℝ)*pair X 2 2)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s1_2])
    change lpNorm p (pair X 2) ≤ ((1 : ℝ)*pair X 2 2)+(1367896715746399/9162100000000000 : ℝ)*((1 : ℝ)*pair X 2 0)+(247242907458089/2290525000000000 : ℝ)*((-1 : ℝ)*pair X 2 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have sp_s2_1 : ((3272462983/5000000000 : ℝ)*X 1 0+(3160829631/10000000000 : ℝ)*X 1 1+(1519188313/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c304086_s2_s2_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_2 : ((6265704333/10000000000 : ℝ)*X 2 0+(-1695424169/5000000000 : ℝ)*X 2 1+(-1577873881/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c304086_s2_s2_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_6 : ((89490241/250000000 : ℝ)*X 0 0+(-270208309/1000000000 : ℝ)*X 0 1+(6464422223/10000000000 : ℝ)*X 0 2+(89490241/250000000 : ℝ)*X 1 0+(-270208309/1000000000 : ℝ)*X 1 1+(6464422223/10000000000 : ℝ)*X 1 2+(89490241/250000000 : ℝ)*X 2 0+(-270208309/1000000000 : ℝ)*X 2 1+(6464422223/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c304086_s2_s2_6 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_7 : ((10895573/1250000000 : ℝ)*X 0 0+(-8237143027/10000000000 : ℝ)*X 0 1+(400548757/1250000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c304086_s2_s2_7 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_8 : ((4006848517/10000000000 : ℝ)*X 1 0+(6277646449/10000000000 : ℝ)*X 1 1+(617063429/2500000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c304086_s2_s2_8 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_9 : ((8602618641/10000000000 : ℝ)*X 2 0+(-813619239/10000000000 : ℝ)*X 2 1+(-1141981563/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c304086_s2_s2_9 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_13 : ((1739249473/5000000000 : ℝ)*X 0 0+(-346755437/2500000000 : ℝ)*X 0 1+(371760821/500000000 : ℝ)*X 0 2+(1739249473/5000000000 : ℝ)*X 1 0+(-346755437/2500000000 : ℝ)*X 1 1+(371760821/500000000 : ℝ)*X 1 2+(1739249473/5000000000 : ℝ)*X 2 0+(-346755437/2500000000 : ℝ)*X 2 1+(371760821/500000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c304086_s2_s2_13 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_14 : ((-415393/10000000000 : ℝ)*X 0 0+(-4188184021/10000000000 : ℝ)*X 0 1+(7478773101/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c304086_s2_s2_14 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_15 : ((351094981/400000000 : ℝ)*X 1 0+(1867237241/10000000000 : ℝ)*X 1 1+(498851163/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c304086_s2_s2_15 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_16 : ((8385264759/10000000000 : ℝ)*X 2 0+(-990138589/5000000000 : ℝ)*X 2 1+(-1585046677/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c304086_s2_s2_16 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_20 : ((68329057/312500000 : ℝ)*X 0 0+(-700896743/5000000000 : ℝ)*X 0 1+(8358652297/10000000000 : ℝ)*X 0 2+(68329057/312500000 : ℝ)*X 1 0+(-700896743/5000000000 : ℝ)*X 1 1+(8358652297/10000000000 : ℝ)*X 1 2+(68329057/312500000 : ℝ)*X 2 0+(-700896743/5000000000 : ℝ)*X 2 1+(8358652297/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c304086_s2_s2_20 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_21 : ((41934423/10000000000 : ℝ)*X 0 0+(-8346617423/10000000000 : ℝ)*X 0 1+(3068578781/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c304086_s2_s2_21 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_22 : ((8676684573/10000000000 : ℝ)*X 1 0+(1510838919/10000000000 : ℝ)*X 1 1+(39300179/250000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c304086_s2_s2_22 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_23 : ((1181520023/2500000000 : ℝ)*X 2 0+(-787216767/2000000000 : ℝ)*X 2 1+(-217598039/500000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c304086_s2_s2_23 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_27 : ((1460747799/2000000000 : ℝ)*X 0 0+(-34412899/312500000 : ℝ)*X 0 1+(3845537519/10000000000 : ℝ)*X 0 2+(1460747799/2000000000 : ℝ)*X 1 0+(-34412899/312500000 : ℝ)*X 1 1+(3845537519/10000000000 : ℝ)*X 1 2+(1460747799/2000000000 : ℝ)*X 2 0+(-34412899/312500000 : ℝ)*X 2 1+(3845537519/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c304086_s2_s2_27 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have ratio_s2_0 : (0 : ℝ) ≤ ((37107/50000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(37107/50000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (210960557356501398952707/32055630620000000000000000000 : ℝ) := by norm_num
    linear_combination (225461080429/500000000000 : ℝ)*(base7) + (266568752701/1000000000000 : ℝ)*(base43) + (751496206077/1000000000000 : ℝ)*(base54) + (98713/40000000000 : ℝ)*(base60) + (166332781843/100000000000 : ℝ)*(major_s2_0) + (10912180201/7812500000 : ℝ)*(major_s2_1) + (14247368943/15625000000 : ℝ)*(major_s2_2) + (14143407/250000000000 : ℝ)*(sp_s2_2) + (592949/31250000000 : ℝ)*(sp_s2_6) + (420247159831/250000000000 : ℝ)*(sp_s2_7) + (1947683509317/1000000000000 : ℝ)*(sp_s2_8) + (92956197691/100000000000 : ℝ)*(sp_s2_9) + (796068077009/1000000000000 : ℝ)*(sp_s2_13) + (31529323/250000000000 : ℝ)*(sp_s2_21) + (274165274149/250000000000 : ℝ)*(f.failure) + (1947683509317/1000000000000 : ℝ)*(f.sum) + (61385206065518620307/214102243325000000000000000000000 : ℝ)*base62 + (452457834703631/1145262500000000000000000000 : ℝ)*base65 + (9075455138181/29210312500000000000000000 : ℝ)*base66 + (673998657069309/4581050000000000000000000000 : ℝ)*base69 + (4464974255039715357/78551264350000000000000000000000 : ℝ)*base70 + (25659980975367/171470000000000000000000000 : ℝ)*base72 + (844480432205181/1168412500000000000000000000 : ℝ)*base75 + (4419598304319/10716875000000000000000000 : ℝ)*base77 + (1109896848127744567/16027815310000000000000000000000 : ℝ)*base78 + (1/1000000000000 : ℝ)*base84 + (2859/3125000000000000 : ℝ)*base86 + (133/1562500000000000 : ℝ)*base89 + (133/1562500000000000 : ℝ)*base91 + hcertificate_margin
  have ratio_s2_1 : (0 : ℝ) ≤ ((-8753/10000 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(-8753/10000 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) := by
    have hcertificate_margin : (0 : ℝ) ≤ (1072289600344408642857/171470000000000000000000000 : ℝ) := by norm_num
    linear_combination (898254635727/1000000000000 : ℝ)*(base7) + (63504564667/1000000000000 : ℝ)*(base33) + (63921/25000000000 : ℝ)*(base40) + (405741263061/250000000000 : ℝ)*(major_s2_0) + (168646961691/100000000000 : ℝ)*(major_s2_1) + (168646961691/100000000000 : ℝ)*(major_s2_2) + (10397513/500000000000 : ℝ)*(sp_s2_1) + (13168689/500000000000 : ℝ)*(sp_s2_2) + (14638447/1000000000000 : ℝ)*(sp_s2_13) + (424661995199/250000000000 : ℝ)*(sp_s2_14) + (408775148753/250000000000 : ℝ)*(sp_s2_15) + (1635117078751/1000000000000 : ℝ)*(sp_s2_16) + (2010158886007/1000000000000 : ℝ)*(sp_s2_20) + (22026091/1000000000000 : ℝ)*(sp_s2_22) + (1111918888727/1000000000000 : ℝ)*(f.failure) + (424661995199/250000000000 : ℝ)*(f.sum) + (336947982790020583/5352556083125000000000000000000 : ℝ)*base62 + (216143044515179/458105000000000000000000000 : ℝ)*base65 + (58101715475707/186946000000000000000000000 : ℝ)*base66 + (20769021873317/45810500000000000000000000 : ℝ)*base69 + (6853926243966927427/78551264350000000000000000000000 : ℝ)*base70 + (3529006885569/171470000000000000000000000 : ℝ)*base73 + (30612781370857/58420625000000000000000000 : ℝ)*base75 + (57843931301647/214337500000000000000000000 : ℝ)*base77 + (3291812210353209849/8013907655000000000000000000000 : ℝ)*base79 + (12307/12500000000000000 : ℝ)*base86 + (193/12500000000000000 : ℝ)*base89 + (193/12500000000000000 : ℝ)*base91 + hcertificate_margin
  have ratio_s2_2 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(85659/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(85659/100000 : ℝ)*X 1 2) := by
    have hcertificate_margin : (0 : ℝ) ≤ (6682555985511007014138024296379/564801717891350000000000000000000000 : ℝ) := by norm_num
    linear_combination (701349760307/1000000000000 : ℝ)*(base7) + (9647223/1000000000000 : ℝ)*(base15) + (25713229289/500000000000 : ℝ)*(base40) + (431110415177/500000000000 : ℝ)*(base43) + (1995691/1000000000000 : ℝ)*(base50) + (1753205431627/1000000000000 : ℝ)*(major_s2_0) + (890984601273/1000000000000 : ℝ)*(major_s2_1) + (1753205431627/1000000000000 : ℝ)*(major_s2_2) + (3419959/100000000000 : ℝ)*(sp_s2_2) + (95363067/1000000000000 : ℝ)*(sp_s2_7) + (262269425987/250000000000 : ℝ)*(sp_s2_21) + (955692125073/500000000000 : ℝ)*(sp_s2_22) + (524569433713/500000000000 : ℝ)*(sp_s2_23) + (371453747571/200000000000 : ℝ)*(sp_s2_27) + (288979744387/250000000000 : ℝ)*(f.failure) + (1911393897369/1000000000000 : ℝ)*(f.sum) + (48204355500063598619/428204486650000000000000000000000 : ℝ)*base62 + (888166811430041/4581050000000000000000000000 : ℝ)*base64 + (640536097947443/934730000000000000000000000 : ℝ)*base67 + (3963067422922743/9162100000000000000000000000 : ℝ)*base69 + (1322136697135314401/6042404950000000000000000000000 : ℝ)*base70 + (13324638416011/26380000000000000000000000 : ℝ)*base73 + (3576344488998227/9347300000000000000000000000 : ℝ)*base74 + (8661624472933/65950000000000000000000000 : ℝ)*base77 + (2376396452375201107/2465817740000000000000000000000 : ℝ)*base79 + (1/1000000000000 : ℝ)*base85 + (621/1562500000000000 : ℝ)*base86 + (621/1562500000000000 : ℝ)*base88 + (621/1562500000000000 : ℝ)*base90 + hcertificate_margin
  exact ⟨ratio_s2_0,ratio_s2_1,ratio_s2_2⟩

end HlawkaSchatten.DiagonalCutoff4

theorem solution (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (18959/12500 : ℝ) (187821/100000 : ℝ) (76617/100000 : ℝ) X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![true, false, true], ![true, false, true]])
    (hprev1 : (0 : ℝ) ≤ ((17147/20000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(17147/20000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-93473/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(-93473/100000 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(91621/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(91621/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((37107/50000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(37107/50000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-8753/10000 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(-8753/10000 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(85659/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(85659/100000 : ℝ)*X 1 2) := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c304086_s2 p hpa hpb X hX hprev1

#print axioms solution
