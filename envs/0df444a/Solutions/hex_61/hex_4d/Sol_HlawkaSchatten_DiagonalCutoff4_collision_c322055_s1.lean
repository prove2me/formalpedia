-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c322055_s1
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-29T01:47:23.533975+00:00
-- url     : https://prove2.me/submissions/b433f1db-f95e-4ecd-aafb-69849f8d5986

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
theorem collision_support_c322055_s1_s1_0 (p : ℝ) (hpa : (41/8 : ℝ) ≤ p) (hpb : p ≤ (83/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-829650293/5000000000 : ℝ)*x 0 + (5627568989/10000000000 : ℝ)*x 1 + (1196522061/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (829650293/5000000000 : ℝ)^83 ≤ (5402670975123/50000000000000 : ℝ)^67 := by
    have hnat : (829650293 : ℕ)^83*50000000000000^67 ≤ 5402670975123^67*5000000000^83 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      829650293 5000000000 5402670975123 50000000000000 83 67 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5627568989/10000000000 : ℝ)^83 ≤ (49056431226363/100000000000000 : ℝ)^67 := by
    have hnat : (5627568989 : ℕ)^83*100000000000000^67 ≤ 49056431226363^67*10000000000^83 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5627568989 10000000000 49056431226363 100000000000000 83 67 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1196522061/2500000000 : ℝ)^83 ≤ (40138226809509/100000000000000 : ℝ)^67 := by
    have hnat : (1196522061 : ℕ)^83*100000000000000^67 ≤ 40138226809509^67*2500000000^83 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1196522061 2500000000 40138226809509 100000000000000 83 67 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (83/16 : ℝ)) 83 67 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-829650293/5000000000 : ℝ), (5627568989/10000000000 : ℝ), (1196522061/2500000000 : ℝ)] ![(5402670975123/50000000000000 : ℝ), (49056431226363/100000000000000 : ℝ), (40138226809509/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-829650293/5000000000 : ℝ)|^83 ≤ (5402670975123/50000000000000 : ℝ)^67
        have hw : |(-829650293/5000000000 : ℝ)|=(829650293/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5627568989/10000000000 : ℝ)|^83 ≤ (49056431226363/100000000000000 : ℝ)^67
        have hw : |(5627568989/10000000000 : ℝ)|=(5627568989/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1196522061/2500000000 : ℝ)|^83 ≤ (40138226809509/100000000000000 : ℝ)^67
        have hw : |(1196522061/2500000000 : ℝ)|=(1196522061/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c322055_s1_s1_2 (p : ℝ) (hpa : (41/8 : ℝ) ≤ p) (hpb : p ≤ (83/16 : ℝ)) (x : Fin 3 → ℝ) :
    (4749435809/10000000000 : ℝ)*x 0 + (2843412189/5000000000 : ℝ)*x 1 + (-1626963713/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4749435809/10000000000 : ℝ)^83 ≤ (7951557475187/20000000000000 : ℝ)^67 := by
    have hnat : (4749435809 : ℕ)^83*20000000000000^67 ≤ 7951557475187^67*10000000000^83 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4749435809 10000000000 7951557475187 20000000000000 83 67 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2843412189/5000000000 : ℝ)^83 ≤ (49697124980893/100000000000000 : ℝ)^67 := by
    have hnat : (2843412189 : ℕ)^83*100000000000000^67 ≤ 49697124980893^67*5000000000^83 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2843412189 5000000000 49697124980893 100000000000000 83 67 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1626963713/10000000000 : ℝ)^83 ≤ (329533988477/3125000000000 : ℝ)^67 := by
    have hnat : (1626963713 : ℕ)^83*3125000000000^67 ≤ 329533988477^67*10000000000^83 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1626963713 10000000000 329533988477 3125000000000 83 67 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (83/16 : ℝ)) 83 67 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4749435809/10000000000 : ℝ), (2843412189/5000000000 : ℝ), (-1626963713/10000000000 : ℝ)] ![(7951557475187/20000000000000 : ℝ), (49697124980893/100000000000000 : ℝ), (329533988477/3125000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4749435809/10000000000 : ℝ)|^83 ≤ (7951557475187/20000000000000 : ℝ)^67
        have hw : |(4749435809/10000000000 : ℝ)|=(4749435809/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2843412189/5000000000 : ℝ)|^83 ≤ (49697124980893/100000000000000 : ℝ)^67
        have hw : |(2843412189/5000000000 : ℝ)|=(2843412189/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1626963713/10000000000 : ℝ)|^83 ≤ (329533988477/3125000000000 : ℝ)^67
        have hw : |(-1626963713/10000000000 : ℝ)|=(1626963713/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c322055_s1_s1_6 (p : ℝ) (hpa : (41/8 : ℝ) ≤ p) (hpb : p ≤ (83/16 : ℝ)) (x : Fin 3 → ℝ) :
    (79064967/125000000 : ℝ)*x 0 + (93978431/250000000 : ℝ)*x 1 + (995548639/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (79064967/125000000 : ℝ)^83 ≤ (56698214670789/100000000000000 : ℝ)^67 := by
    have hnat : (79064967 : ℕ)^83*100000000000000^67 ≤ 56698214670789^67*125000000^83 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      79064967 125000000 56698214670789 100000000000000 83 67 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (93978431/250000000 : ℝ)^83 ≤ (29758888234239/100000000000000 : ℝ)^67 := by
    have hnat : (93978431 : ℕ)^83*100000000000000^67 ≤ 29758888234239^67*250000000^83 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      93978431 250000000 29758888234239 100000000000000 83 67 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (995548639/5000000000 : ℝ)^83 ≤ (21160776687/156250000000 : ℝ)^67 := by
    have hnat : (995548639 : ℕ)^83*156250000000^67 ≤ 21160776687^67*5000000000^83 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      995548639 5000000000 21160776687 156250000000 83 67 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (83/16 : ℝ)) 83 67 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(79064967/125000000 : ℝ), (93978431/250000000 : ℝ), (995548639/5000000000 : ℝ)] ![(56698214670789/100000000000000 : ℝ), (29758888234239/100000000000000 : ℝ), (21160776687/156250000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(79064967/125000000 : ℝ)|^83 ≤ (56698214670789/100000000000000 : ℝ)^67
        have hw : |(79064967/125000000 : ℝ)|=(79064967/125000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(93978431/250000000 : ℝ)|^83 ≤ (29758888234239/100000000000000 : ℝ)^67
        have hw : |(93978431/250000000 : ℝ)|=(93978431/250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(995548639/5000000000 : ℝ)|^83 ≤ (21160776687/156250000000 : ℝ)^67
        have hw : |(995548639/5000000000 : ℝ)|=(995548639/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c322055_s1_s1_7 (p : ℝ) (hpa : (41/8 : ℝ) ≤ p) (hpb : p ≤ (83/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-40025463/312500000 : ℝ)*x 0 + (4974860519/10000000000 : ℝ)*x 1 + (5719476007/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (40025463/312500000 : ℝ)^83 ≤ (3920295077341/50000000000000 : ℝ)^67 := by
    have hnat : (40025463 : ℕ)^83*50000000000000^67 ≤ 3920295077341^67*312500000^83 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      40025463 312500000 3920295077341 50000000000000 83 67 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4974860519/10000000000 : ℝ)^83 ≤ (21054279499357/50000000000000 : ℝ)^67 := by
    have hnat : (4974860519 : ℕ)^83*50000000000000^67 ≤ 21054279499357^67*10000000000^83 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4974860519 10000000000 21054279499357 50000000000000 83 67 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5719476007/10000000000 : ℝ)^83 ≤ (12512712707023/25000000000000 : ℝ)^67 := by
    have hnat : (5719476007 : ℕ)^83*25000000000000^67 ≤ 12512712707023^67*10000000000^83 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5719476007 10000000000 12512712707023 25000000000000 83 67 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (83/16 : ℝ)) 83 67 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-40025463/312500000 : ℝ), (4974860519/10000000000 : ℝ), (5719476007/10000000000 : ℝ)] ![(3920295077341/50000000000000 : ℝ), (21054279499357/50000000000000 : ℝ), (12512712707023/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-40025463/312500000 : ℝ)|^83 ≤ (3920295077341/50000000000000 : ℝ)^67
        have hw : |(-40025463/312500000 : ℝ)|=(40025463/312500000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4974860519/10000000000 : ℝ)|^83 ≤ (21054279499357/50000000000000 : ℝ)^67
        have hw : |(4974860519/10000000000 : ℝ)|=(4974860519/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5719476007/10000000000 : ℝ)|^83 ≤ (12512712707023/25000000000000 : ℝ)^67
        have hw : |(5719476007/10000000000 : ℝ)|=(5719476007/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c322055_s1_s1_8 (p : ℝ) (hpa : (41/8 : ℝ) ≤ p) (hpb : p ≤ (83/16 : ℝ)) (x : Fin 3 → ℝ) :
    (4634377019/10000000000 : ℝ)*x 0 + (-6207831/625000000 : ℝ)*x 1 + (335943501/500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4634377019/10000000000 : ℝ)^83 ≤ (771361752289/2000000000000 : ℝ)^67 := by
    have hnat : (4634377019 : ℕ)^83*2000000000000^67 ≤ 771361752289^67*10000000000^83 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4634377019 10000000000 771361752289 2000000000000 83 67 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (6207831/625000000 : ℝ)^83 ≤ (330176231679/100000000000000 : ℝ)^67 := by
    have hnat : (6207831 : ℕ)^83*100000000000000^67 ≤ 330176231679^67*625000000^83 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6207831 625000000 330176231679 100000000000000 83 67 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (335943501/500000000 : ℝ)^83 ≤ (15275434035819/25000000000000 : ℝ)^67 := by
    have hnat : (335943501 : ℕ)^83*25000000000000^67 ≤ 15275434035819^67*500000000^83 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      335943501 500000000 15275434035819 25000000000000 83 67 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (83/16 : ℝ)) 83 67 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4634377019/10000000000 : ℝ), (-6207831/625000000 : ℝ), (335943501/500000000 : ℝ)] ![(771361752289/2000000000000 : ℝ), (330176231679/100000000000000 : ℝ), (15275434035819/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4634377019/10000000000 : ℝ)|^83 ≤ (771361752289/2000000000000 : ℝ)^67
        have hw : |(4634377019/10000000000 : ℝ)|=(4634377019/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-6207831/625000000 : ℝ)|^83 ≤ (330176231679/100000000000000 : ℝ)^67
        have hw : |(-6207831/625000000 : ℝ)|=(6207831/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(335943501/500000000 : ℝ)|^83 ≤ (15275434035819/25000000000000 : ℝ)^67
        have hw : |(335943501/500000000 : ℝ)|=(335943501/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c322055_s1_s1_9 (p : ℝ) (hpa : (41/8 : ℝ) ≤ p) (hpb : p ≤ (83/16 : ℝ)) (x : Fin 3 → ℝ) :
    (144264047/312500000 : ℝ)*x 0 + (6400460863/10000000000 : ℝ)*x 1 + (-756158341/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (144264047/312500000 : ℝ)^83 ≤ (38383348318169/100000000000000 : ℝ)^67 := by
    have hnat : (144264047 : ℕ)^83*100000000000000^67 ≤ 38383348318169^67*312500000^83 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      144264047 312500000 38383348318169 100000000000000 83 67 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (6400460863/10000000000 : ℝ)^83 ≤ (57535161304697/100000000000000 : ℝ)^67 := by
    have hnat : (6400460863 : ℕ)^83*100000000000000^67 ≤ 57535161304697^67*10000000000^83 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6400460863 10000000000 57535161304697 100000000000000 83 67 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (756158341/10000000000 : ℝ)^83 ≤ (4081490371241/100000000000000 : ℝ)^67 := by
    have hnat : (756158341 : ℕ)^83*100000000000000^67 ≤ 4081490371241^67*10000000000^83 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      756158341 10000000000 4081490371241 100000000000000 83 67 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (83/16 : ℝ)) 83 67 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(144264047/312500000 : ℝ), (6400460863/10000000000 : ℝ), (-756158341/10000000000 : ℝ)] ![(38383348318169/100000000000000 : ℝ), (57535161304697/100000000000000 : ℝ), (4081490371241/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(144264047/312500000 : ℝ)|^83 ≤ (38383348318169/100000000000000 : ℝ)^67
        have hw : |(144264047/312500000 : ℝ)|=(144264047/312500000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(6400460863/10000000000 : ℝ)|^83 ≤ (57535161304697/100000000000000 : ℝ)^67
        have hw : |(6400460863/10000000000 : ℝ)|=(6400460863/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-756158341/10000000000 : ℝ)|^83 ≤ (4081490371241/100000000000000 : ℝ)^67
        have hw : |(-756158341/10000000000 : ℝ)|=(756158341/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c322055_s1_s1_13 (p : ℝ) (hpa : (41/8 : ℝ) ≤ p) (hpb : p ≤ (83/16 : ℝ)) (x : Fin 3 → ℝ) :
    (5196498849/10000000000 : ℝ)*x 0 + (1156561123/2000000000 : ℝ)*x 1 + (43217817/500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5196498849/10000000000 : ℝ)^83 ≤ (22222396389979/50000000000000 : ℝ)^67 := by
    have hnat : (5196498849 : ℕ)^83*50000000000000^67 ≤ 22222396389979^67*10000000000^83 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5196498849 10000000000 22222396389979 50000000000000 83 67 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1156561123/2000000000 : ℝ)^83 ≤ (25369147561231/50000000000000 : ℝ)^67 := by
    have hnat : (1156561123 : ℕ)^83*50000000000000^67 ≤ 25369147561231^67*2000000000^83 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1156561123 2000000000 25369147561231 50000000000000 83 67 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (43217817/500000000 : ℝ)^83 ≤ (2408456040763/50000000000000 : ℝ)^67 := by
    have hnat : (43217817 : ℕ)^83*50000000000000^67 ≤ 2408456040763^67*500000000^83 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      43217817 500000000 2408456040763 50000000000000 83 67 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (83/16 : ℝ)) 83 67 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5196498849/10000000000 : ℝ), (1156561123/2000000000 : ℝ), (43217817/500000000 : ℝ)] ![(22222396389979/50000000000000 : ℝ), (25369147561231/50000000000000 : ℝ), (2408456040763/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5196498849/10000000000 : ℝ)|^83 ≤ (22222396389979/50000000000000 : ℝ)^67
        have hw : |(5196498849/10000000000 : ℝ)|=(5196498849/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1156561123/2000000000 : ℝ)|^83 ≤ (25369147561231/50000000000000 : ℝ)^67
        have hw : |(1156561123/2000000000 : ℝ)|=(1156561123/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(43217817/500000000 : ℝ)|^83 ≤ (2408456040763/50000000000000 : ℝ)^67
        have hw : |(43217817/500000000 : ℝ)|=(43217817/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c322055_s1_s1_14 (p : ℝ) (hpa : (41/8 : ℝ) ≤ p) (hpb : p ≤ (83/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-321517071/5000000000 : ℝ)*x 0 + (2624869967/5000000000 : ℝ)*x 1 + (5866658229/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (321517071/5000000000 : ℝ)^83 ≤ (3339129053831/100000000000000 : ℝ)^67 := by
    have hnat : (321517071 : ℕ)^83*100000000000000^67 ≤ 3339129053831^67*5000000000^83 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      321517071 5000000000 3339129053831 100000000000000 83 67 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2624869967/5000000000 : ℝ)^83 ≤ (1800383458697/4000000000000 : ℝ)^67 := by
    have hnat : (2624869967 : ℕ)^83*4000000000000^67 ≤ 1800383458697^67*5000000000^83 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2624869967 5000000000 1800383458697 4000000000000 83 67 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5866658229/10000000000 : ℝ)^83 ≤ (51651284463677/100000000000000 : ℝ)^67 := by
    have hnat : (5866658229 : ℕ)^83*100000000000000^67 ≤ 51651284463677^67*10000000000^83 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5866658229 10000000000 51651284463677 100000000000000 83 67 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (83/16 : ℝ)) 83 67 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-321517071/5000000000 : ℝ), (2624869967/5000000000 : ℝ), (5866658229/10000000000 : ℝ)] ![(3339129053831/100000000000000 : ℝ), (1800383458697/4000000000000 : ℝ), (51651284463677/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-321517071/5000000000 : ℝ)|^83 ≤ (3339129053831/100000000000000 : ℝ)^67
        have hw : |(-321517071/5000000000 : ℝ)|=(321517071/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2624869967/5000000000 : ℝ)|^83 ≤ (1800383458697/4000000000000 : ℝ)^67
        have hw : |(2624869967/5000000000 : ℝ)|=(2624869967/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5866658229/10000000000 : ℝ)|^83 ≤ (51651284463677/100000000000000 : ℝ)^67
        have hw : |(5866658229/10000000000 : ℝ)|=(5866658229/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c322055_s1_s1_15 (p : ℝ) (hpa : (41/8 : ℝ) ≤ p) (hpb : p ≤ (83/16 : ℝ)) (x : Fin 3 → ℝ) :
    (4355816881/10000000000 : ℝ)*x 0 + (-557675013/10000000000 : ℝ)*x 1 + (1688190113/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4355816881/10000000000 : ℝ)^83 ≤ (1428687595301/4000000000000 : ℝ)^67 := by
    have hnat : (4355816881 : ℕ)^83*4000000000000^67 ≤ 1428687595301^67*10000000000^83 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4355816881 10000000000 1428687595301 4000000000000 83 67 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (557675013/10000000000 : ℝ)^83 ≤ (2799042733803/100000000000000 : ℝ)^67 := by
    have hnat : (557675013 : ℕ)^83*100000000000000^67 ≤ 2799042733803^67*10000000000^83 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      557675013 10000000000 2799042733803 100000000000000 83 67 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1688190113/2500000000 : ℝ)^83 ≤ (1229675347317/2000000000000 : ℝ)^67 := by
    have hnat : (1688190113 : ℕ)^83*2000000000000^67 ≤ 1229675347317^67*2500000000^83 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1688190113 2500000000 1229675347317 2000000000000 83 67 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (83/16 : ℝ)) 83 67 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4355816881/10000000000 : ℝ), (-557675013/10000000000 : ℝ), (1688190113/2500000000 : ℝ)] ![(1428687595301/4000000000000 : ℝ), (2799042733803/100000000000000 : ℝ), (1229675347317/2000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4355816881/10000000000 : ℝ)|^83 ≤ (1428687595301/4000000000000 : ℝ)^67
        have hw : |(4355816881/10000000000 : ℝ)|=(4355816881/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-557675013/10000000000 : ℝ)|^83 ≤ (2799042733803/100000000000000 : ℝ)^67
        have hw : |(-557675013/10000000000 : ℝ)|=(557675013/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1688190113/2500000000 : ℝ)|^83 ≤ (1229675347317/2000000000000 : ℝ)^67
        have hw : |(1688190113/2500000000 : ℝ)|=(1688190113/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c322055_s1_s1_16 (p : ℝ) (hpa : (41/8 : ℝ) ≤ p) (hpb : p ≤ (83/16 : ℝ)) (x : Fin 3 → ℝ) :
    (46625931/80000000 : ℝ)*x 0 + (1061914633/2000000000 : ℝ)*x 1 + (-304488033/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (46625931/80000000 : ℝ)^83 ≤ (51232611270941/100000000000000 : ℝ)^67 := by
    have hnat : (46625931 : ℕ)^83*100000000000000^67 ≤ 51232611270941^67*80000000^83 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      46625931 80000000 51232611270941 100000000000000 83 67 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1061914633/2000000000 : ℝ)^83 ≤ (9129189008583/20000000000000 : ℝ)^67 := by
    have hnat : (1061914633 : ℕ)^83*20000000000000^67 ≤ 9129189008583^67*2000000000^83 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1061914633 2000000000 9129189008583 20000000000000 83 67 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (304488033/5000000000 : ℝ)^83 ≤ (97545114633/3125000000000 : ℝ)^67 := by
    have hnat : (304488033 : ℕ)^83*3125000000000^67 ≤ 97545114633^67*5000000000^83 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      304488033 5000000000 97545114633 3125000000000 83 67 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (83/16 : ℝ)) 83 67 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(46625931/80000000 : ℝ), (1061914633/2000000000 : ℝ), (-304488033/5000000000 : ℝ)] ![(51232611270941/100000000000000 : ℝ), (9129189008583/20000000000000 : ℝ), (97545114633/3125000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(46625931/80000000 : ℝ)|^83 ≤ (51232611270941/100000000000000 : ℝ)^67
        have hw : |(46625931/80000000 : ℝ)|=(46625931/80000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1061914633/2000000000 : ℝ)|^83 ≤ (9129189008583/20000000000000 : ℝ)^67
        have hw : |(1061914633/2000000000 : ℝ)|=(1061914633/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-304488033/5000000000 : ℝ)|^83 ≤ (97545114633/3125000000000 : ℝ)^67
        have hw : |(-304488033/5000000000 : ℝ)|=(304488033/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c322055_s1_s1_20 (p : ℝ) (hpa : (41/8 : ℝ) ≤ p) (hpb : p ≤ (83/16 : ℝ)) (x : Fin 3 → ℝ) :
    (381734073/500000000 : ℝ)*x 0 + (796943243/2500000000 : ℝ)*x 1 + (191859267/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (381734073/500000000 : ℝ)^83 ≤ (8947685425863/12500000000000 : ℝ)^67 := by
    have hnat : (381734073 : ℕ)^83*12500000000000^67 ≤ 8947685425863^67*500000000^83 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      381734073 500000000 8947685425863 12500000000000 83 67 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (796943243/2500000000 : ℝ)^83 ≤ (24261475360561/100000000000000 : ℝ)^67 := by
    have hnat : (796943243 : ℕ)^83*100000000000000^67 ≤ 24261475360561^67*2500000000^83 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      796943243 2500000000 24261475360561 100000000000000 83 67 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (191859267/2500000000 : ℝ)^83 ≤ (4157041209709/100000000000000 : ℝ)^67 := by
    have hnat : (191859267 : ℕ)^83*100000000000000^67 ≤ 4157041209709^67*2500000000^83 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      191859267 2500000000 4157041209709 100000000000000 83 67 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (83/16 : ℝ)) 83 67 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(381734073/500000000 : ℝ), (796943243/2500000000 : ℝ), (191859267/2500000000 : ℝ)] ![(8947685425863/12500000000000 : ℝ), (24261475360561/100000000000000 : ℝ), (4157041209709/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(381734073/500000000 : ℝ)|^83 ≤ (8947685425863/12500000000000 : ℝ)^67
        have hw : |(381734073/500000000 : ℝ)|=(381734073/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(796943243/2500000000 : ℝ)|^83 ≤ (24261475360561/100000000000000 : ℝ)^67
        have hw : |(796943243/2500000000 : ℝ)|=(796943243/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(191859267/2500000000 : ℝ)|^83 ≤ (4157041209709/100000000000000 : ℝ)^67
        have hw : |(191859267/2500000000 : ℝ)|=(191859267/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c322055_s1_s1_21 (p : ℝ) (hpa : (41/8 : ℝ) ≤ p) (hpb : p ≤ (83/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-361739631/5000000000 : ℝ)*x 0 + (6241812157/10000000000 : ℝ)*x 1 + (961526163/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (361739631/5000000000 : ℝ)^83 ≤ (1932058318903/50000000000000 : ℝ)^67 := by
    have hnat : (361739631 : ℕ)^83*50000000000000^67 ≤ 1932058318903^67*5000000000^83 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      361739631 5000000000 1932058318903 50000000000000 83 67 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (6241812157/10000000000 : ℝ)^83 ≤ (27886863502563/50000000000000 : ℝ)^67 := by
    have hnat : (6241812157 : ℕ)^83*50000000000000^67 ≤ 27886863502563^67*10000000000^83 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6241812157 10000000000 27886863502563 50000000000000 83 67 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (961526163/2000000000 : ℝ)^83 ≤ (40362156347139/100000000000000 : ℝ)^67 := by
    have hnat : (961526163 : ℕ)^83*100000000000000^67 ≤ 40362156347139^67*2000000000^83 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      961526163 2000000000 40362156347139 100000000000000 83 67 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (83/16 : ℝ)) 83 67 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-361739631/5000000000 : ℝ), (6241812157/10000000000 : ℝ), (961526163/2000000000 : ℝ)] ![(1932058318903/50000000000000 : ℝ), (27886863502563/50000000000000 : ℝ), (40362156347139/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-361739631/5000000000 : ℝ)|^83 ≤ (1932058318903/50000000000000 : ℝ)^67
        have hw : |(-361739631/5000000000 : ℝ)|=(361739631/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(6241812157/10000000000 : ℝ)|^83 ≤ (27886863502563/50000000000000 : ℝ)^67
        have hw : |(6241812157/10000000000 : ℝ)|=(6241812157/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(961526163/2000000000 : ℝ)|^83 ≤ (40362156347139/100000000000000 : ℝ)^67
        have hw : |(961526163/2000000000 : ℝ)|=(961526163/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c322055_s1_s1_22 (p : ℝ) (hpa : (41/8 : ℝ) ≤ p) (hpb : p ≤ (83/16 : ℝ)) (x : Fin 3 → ℝ) :
    (115314473/200000000 : ℝ)*x 0 + (-41174859/5000000000 : ℝ)*x 1 + (1409880523/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (115314473/200000000 : ℝ)^83 ≤ (5055269208783/10000000000000 : ℝ)^67 := by
    have hnat : (115314473 : ℕ)^83*10000000000000^67 ≤ 5055269208783^67*200000000^83 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      115314473 200000000 5055269208783 10000000000000 83 67 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (41174859/5000000000 : ℝ)^83 ≤ (65440980019/25000000000000 : ℝ)^67 := by
    have hnat : (41174859 : ℕ)^83*25000000000000^67 ≤ 65440980019^67*5000000000^83 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      41174859 5000000000 65440980019 25000000000000 83 67 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1409880523/2500000000 : ℝ)^83 ≤ (24592771990199/50000000000000 : ℝ)^67 := by
    have hnat : (1409880523 : ℕ)^83*50000000000000^67 ≤ 24592771990199^67*2500000000^83 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1409880523 2500000000 24592771990199 50000000000000 83 67 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (83/16 : ℝ)) 83 67 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(115314473/200000000 : ℝ), (-41174859/5000000000 : ℝ), (1409880523/2500000000 : ℝ)] ![(5055269208783/10000000000000 : ℝ), (65440980019/25000000000000 : ℝ), (24592771990199/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(115314473/200000000 : ℝ)|^83 ≤ (5055269208783/10000000000000 : ℝ)^67
        have hw : |(115314473/200000000 : ℝ)|=(115314473/200000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-41174859/5000000000 : ℝ)|^83 ≤ (65440980019/25000000000000 : ℝ)^67
        have hw : |(-41174859/5000000000 : ℝ)|=(41174859/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1409880523/2500000000 : ℝ)|^83 ≤ (24592771990199/50000000000000 : ℝ)^67
        have hw : |(1409880523/2500000000 : ℝ)|=(1409880523/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c322055_s1_s1_23 (p : ℝ) (hpa : (41/8 : ℝ) ≤ p) (hpb : p ≤ (83/16 : ℝ)) (x : Fin 3 → ℝ) :
    (107756269/250000000 : ℝ)*x 0 + (256697457/400000000 : ℝ)*x 1 + (-292894791/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (107756269/250000000 : ℝ)^83 ≤ (35254905986221/100000000000000 : ℝ)^67 := by
    have hnat : (107756269 : ℕ)^83*100000000000000^67 ≤ 35254905986221^67*250000000^83 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      107756269 250000000 35254905986221 100000000000000 83 67 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (256697457/400000000 : ℝ)^83 ≤ (28862129657679/50000000000000 : ℝ)^67 := by
    have hnat : (256697457 : ℕ)^83*50000000000000^67 ≤ 28862129657679^67*400000000^83 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      256697457 400000000 28862129657679 50000000000000 83 67 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (292894791/2500000000 : ℝ)^83 ≤ (702083468737/10000000000000 : ℝ)^67 := by
    have hnat : (292894791 : ℕ)^83*10000000000000^67 ≤ 702083468737^67*2500000000^83 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      292894791 2500000000 702083468737 10000000000000 83 67 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (83/16 : ℝ)) 83 67 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(107756269/250000000 : ℝ), (256697457/400000000 : ℝ), (-292894791/2500000000 : ℝ)] ![(35254905986221/100000000000000 : ℝ), (28862129657679/50000000000000 : ℝ), (702083468737/10000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(107756269/250000000 : ℝ)|^83 ≤ (35254905986221/100000000000000 : ℝ)^67
        have hw : |(107756269/250000000 : ℝ)|=(107756269/250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(256697457/400000000 : ℝ)|^83 ≤ (28862129657679/50000000000000 : ℝ)^67
        have hw : |(256697457/400000000 : ℝ)|=(256697457/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-292894791/2500000000 : ℝ)|^83 ≤ (702083468737/10000000000000 : ℝ)^67
        have hw : |(-292894791/2500000000 : ℝ)|=(292894791/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c322055_s1_s1_27 (p : ℝ) (hpa : (41/8 : ℝ) ≤ p) (hpb : p ≤ (83/16 : ℝ)) (x : Fin 3 → ℝ) :
    (7713722531/10000000000 : ℝ)*x 0 + (2159576737/10000000000 : ℝ)*x 1 + (1869123511/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (7713722531/10000000000 : ℝ)^83 ≤ (36250332167901/50000000000000 : ℝ)^67 := by
    have hnat : (7713722531 : ℕ)^83*50000000000000^67 ≤ 36250332167901^67*10000000000^83 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      7713722531 10000000000 36250332167901 50000000000000 83 67 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2159576737/10000000000 : ℝ)^83 ≤ (2995310809017/20000000000000 : ℝ)^67 := by
    have hnat : (2159576737 : ℕ)^83*20000000000000^67 ≤ 2995310809017^67*10000000000^83 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2159576737 10000000000 2995310809017 20000000000000 83 67 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1869123511/10000000000 : ℝ)^83 ≤ (12522781598347/100000000000000 : ℝ)^67 := by
    have hnat : (1869123511 : ℕ)^83*100000000000000^67 ≤ 12522781598347^67*10000000000^83 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1869123511 10000000000 12522781598347 100000000000000 83 67 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (83/16 : ℝ)) 83 67 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(7713722531/10000000000 : ℝ), (2159576737/10000000000 : ℝ), (1869123511/10000000000 : ℝ)] ![(36250332167901/50000000000000 : ℝ), (2995310809017/20000000000000 : ℝ), (12522781598347/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(7713722531/10000000000 : ℝ)|^83 ≤ (36250332167901/50000000000000 : ℝ)^67
        have hw : |(7713722531/10000000000 : ℝ)|=(7713722531/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2159576737/10000000000 : ℝ)|^83 ≤ (2995310809017/20000000000000 : ℝ)^67
        have hw : |(2159576737/10000000000 : ℝ)|=(2159576737/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1869123511/10000000000 : ℝ)|^83 ≤ (12522781598347/100000000000000 : ℝ)^67
        have hw : |(1869123511/10000000000 : ℝ)|=(1869123511/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_c322055_s1 (p : ℝ) (hpa : (41/8 : ℝ) ≤ p) (hpb : p ≤ (83/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (19299/10000 : ℝ) (167697/100000 : ℝ) (2522/3125 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, true]])
    (hprev0 : (0 : ℝ) ≤ ((8937/12500 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(8937/12500 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(68323/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(68323/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(869/1250 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(869/1250 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((42029/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(42029/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(42443/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(42443/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(10647/25000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(10647/25000 : ℝ)*X 1 2) := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : RawLinearData _ _ X N P T := raw_linear_data (by linarith : (1 : ℝ) ≤ p) X hX.raw
  have bounds := raw_linear_data_bounds f (by norm_num)
  have main0 : (2522/3125 : ℝ)*P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.main 0
    change (2522/3125 : ℝ)*P 0 ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order0 : 0 ≤ ((1 : ℝ)*(X 1 2+X 2 2)) ∧ ((1 : ℝ)*(X 1 2+X 2 2)) ≤ ((1 : ℝ)*(X 1 1+X 2 1)) ∧ ((1 : ℝ)*(X 1 1+X 2 1)) ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.ordered 0
    change 0 ≤ ((1 : ℝ)*pair X 0 2) ∧ ((1 : ℝ)*pair X 0 2) ≤ ((1 : ℝ)*pair X 0 1) ∧ ((1 : ℝ)*pair X 0 1) ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main1 : (2522/3125 : ℝ)*P 1 ≤ ((1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.main 1
    change (2522/3125 : ℝ)*P 1 ≤ ((1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order1 : 0 ≤ ((-1 : ℝ)*(X 0 2+X 2 2)) ∧ ((-1 : ℝ)*(X 0 2+X 2 2)) ≤ ((1 : ℝ)*(X 0 0+X 2 0)) ∧ ((1 : ℝ)*(X 0 0+X 2 0)) ≤ ((1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.ordered 1
    change 0 ≤ ((-1 : ℝ)*pair X 1 2) ∧ ((-1 : ℝ)*pair X 1 2) ≤ ((1 : ℝ)*pair X 1 0) ∧ ((1 : ℝ)*pair X 1 0) ≤ ((1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main2 : (2522/3125 : ℝ)*P 2 ≤ ((1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.main 2
    change (2522/3125 : ℝ)*P 2 ≤ ((1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order2 : 0 ≤ ((1 : ℝ)*(X 0 1+X 1 1)) ∧ ((1 : ℝ)*(X 0 1+X 1 1)) ≤ ((1 : ℝ)*(X 0 0+X 1 0)) ∧ ((1 : ℝ)*(X 0 0+X 1 0)) ≤ ((1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.ordered 2
    change 0 ≤ ((1 : ℝ)*pair X 2 1) ∧ ((1 : ℝ)*pair X 2 1) ≤ ((1 : ℝ)*pair X 2 0) ∧ ((1 : ℝ)*pair X 2 0) ≤ ((1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have base15 : ((1 : ℝ)*X 1 0+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    linarith only [(f.coord 1 0).2]
  have base19 : ((1 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    linarith only [(f.coord 1 2).2]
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
  rcases hprev0 with ⟨ratio_s0_0,ratio_s0_1,ratio_s0_2⟩
  have s1_pow0 : (8937/12500 : ℝ) ^ (41/8 : ℝ) ≤ (17914056628956763533/100000000000000000000 : ℝ) := by
    have hpowers : (8937/12500 : ℝ)^41 ≤ (17914056628956763533/100000000000000000000 : ℝ)^8 := by
      have hnat : (8937 : ℕ)^41*100000000000000000000^8 ≤ 17914056628956763533^8*12500^41 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        8937 12500 17914056628956763533 100000000000000000000 41 8 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (8937/12500 : ℝ)) (X := (17914056628956763533/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 41 8 (by norm_num) hpowers
    exact h
  have s1_corner0a : (117914056628956763533/100000000000000000000 : ℝ) ≤ (2065351676058101/2000000000000000 : ℝ) ^ (41/8 : ℝ) := by
    have hpowers : (117914056628956763533/100000000000000000000 : ℝ)^8 ≤ (2065351676058101/2000000000000000 : ℝ)^41 := by
      have hnat : (117914056628956763533 : ℕ)^8*2000000000000000^41 ≤ 2065351676058101^41*100000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        117914056628956763533 100000000000000000000 2065351676058101 2000000000000000 8 41 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2065351676058101/2000000000000000 : ℝ)) (X := (117914056628956763533/100000000000000000000 : ℝ)) (by norm_num) 41 8 (by norm_num) hpowers
    exact h
  have s1_corner0b : (67914056628956763533/50000000000000000000 : ℝ) ≤ (5307856925797459/5000000000000000 : ℝ) ^ (41/8 : ℝ) := by
    have hpowers : (67914056628956763533/50000000000000000000 : ℝ)^8 ≤ (5307856925797459/5000000000000000 : ℝ)^41 := by
      have hnat : (67914056628956763533 : ℕ)^8*5000000000000000^41 ≤ 5307856925797459^41*50000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        67914056628956763533 50000000000000000000 5307856925797459 5000000000000000 8 41 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5307856925797459/5000000000000000 : ℝ)) (X := (67914056628956763533/50000000000000000000 : ℝ)) (by norm_num) 41 8 (by norm_num) hpowers
    exact h
  have major_s1_0 : P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0))+(7261297339789/158880000000000 : ℝ)*((1 : ℝ)*(X 1 1+X 2 1))+(288955471304413/7149600000000000 : ℝ)*((1 : ℝ)*(X 1 2+X 2 2)) := by
    have hh := chart_majorant (a := (41/8 : ℝ)) (rho := (8937/12500 : ℝ)) (alpha := (7261297339789/158880000000000 : ℝ)) (beta := (288955471304413/7149600000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s1_pow0,s1_corner0a]) (by linarith only [s1_pow0,s1_corner0b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, true]] hX 0 (by
        change ((1 : ℝ)*pair X 0 1) ≤ (8937/12500 : ℝ)*((1 : ℝ)*pair X 0 0)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s0_0])
    change lpNorm p (pair X 0) ≤ ((1 : ℝ)*pair X 0 0)+(7261297339789/158880000000000 : ℝ)*((1 : ℝ)*pair X 0 1)+(288955471304413/7149600000000000 : ℝ)*((1 : ℝ)*pair X 0 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s1_pow1 : (68323/100000 : ℝ) ^ (41/8 : ℝ) ≤ (1774457151793031233/12500000000000000000 : ℝ) := by
    have hpowers : (68323/100000 : ℝ)^41 ≤ (1774457151793031233/12500000000000000000 : ℝ)^8 := by
      have hnat : (68323 : ℕ)^41*12500000000000000000^8 ≤ 1774457151793031233^8*100000^41 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        68323 100000 1774457151793031233 12500000000000000000 41 8 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (68323/100000 : ℝ)) (X := (1774457151793031233/12500000000000000000 : ℝ)) (by norm_num) (by norm_num) 41 8 (by norm_num) hpowers
    exact h
  have s1_corner1a : (14274457151793031233/12500000000000000000 : ℝ) ≤ (2052478874765387/2000000000000000 : ℝ) ^ (41/8 : ℝ) := by
    have hpowers : (14274457151793031233/12500000000000000000 : ℝ)^8 ≤ (2052478874765387/2000000000000000 : ℝ)^41 := by
      have hnat : (14274457151793031233 : ℕ)^8*2000000000000000^41 ≤ 2052478874765387^41*12500000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        14274457151793031233 12500000000000000000 2052478874765387 2000000000000000 8 41 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2052478874765387/2000000000000000 : ℝ)) (X := (14274457151793031233/12500000000000000000 : ℝ)) (by norm_num) 41 8 (by norm_num) hpowers
    exact h
  have s1_corner1b : (8024457151793031233/6250000000000000000 : ℝ) ≤ (10499719253165633/10000000000000000 : ℝ) ^ (41/8 : ℝ) := by
    have hpowers : (8024457151793031233/6250000000000000000 : ℝ)^8 ≤ (10499719253165633/10000000000000000 : ℝ)^41 := by
      have hnat : (8024457151793031233 : ℕ)^8*10000000000000000^41 ≤ 10499719253165633^41*6250000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        8024457151793031233 6250000000000000000 10499719253165633 10000000000000000 8 41 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10499719253165633/10000000000000000 : ℝ)) (X := (8024457151793031233/6250000000000000000 : ℝ)) (by norm_num) 41 8 (by norm_num) hpowers
    exact h
  have major_s1_1 : P 1 ≤ ((1 : ℝ)*(X 0 1+X 2 1))+(52478874765387/1366460000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 2 0))+(118662439669349/3416150000000000 : ℝ)*((-1 : ℝ)*(X 0 2+X 2 2)) := by
    have hh := chart_majorant (a := (41/8 : ℝ)) (rho := (68323/100000 : ℝ)) (alpha := (52478874765387/1366460000000000 : ℝ)) (beta := (118662439669349/3416150000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s1_pow1,s1_corner1a]) (by linarith only [s1_pow1,s1_corner1b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, true]] hX 1 (by
        change ((1 : ℝ)*pair X 1 0) ≤ (68323/100000 : ℝ)*((1 : ℝ)*pair X 1 1)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s0_1])
    change lpNorm p (pair X 1) ≤ ((1 : ℝ)*pair X 1 1)+(52478874765387/1366460000000000 : ℝ)*((1 : ℝ)*pair X 1 0)+(118662439669349/3416150000000000 : ℝ)*((-1 : ℝ)*pair X 1 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s1_pow2 : (869/1250 : ℝ) ^ (41/8 : ℝ) ≤ (3103434139459441317/20000000000000000000 : ℝ) := by
    have hpowers : (869/1250 : ℝ)^41 ≤ (3103434139459441317/20000000000000000000 : ℝ)^8 := by
      have hnat : (869 : ℕ)^41*20000000000000000000^8 ≤ 3103434139459441317^8*1250^41 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        869 1250 3103434139459441317 20000000000000000000 41 8 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (869/1250 : ℝ)) (X := (3103434139459441317/20000000000000000000 : ℝ)) (by norm_num) (by norm_num) 41 8 (by norm_num) hpowers
    exact h
  have s1_corner2a : (23103434139459441317/20000000000000000000 : ℝ) ≤ (10285459910633867/10000000000000000 : ℝ) ^ (41/8 : ℝ) := by
    have hpowers : (23103434139459441317/20000000000000000000 : ℝ)^8 ≤ (10285459910633867/10000000000000000 : ℝ)^41 := by
      have hnat : (23103434139459441317 : ℕ)^8*10000000000000000^41 ≤ 10285459910633867^41*20000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        23103434139459441317 20000000000000000000 10285459910633867 10000000000000000 8 41 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10285459910633867/10000000000000000 : ℝ)) (X := (23103434139459441317/20000000000000000000 : ℝ)) (by norm_num) 41 8 (by norm_num) hpowers
    exact h
  have s1_corner2b : (13103434139459441317/10000000000000000000 : ℝ) ≤ (2635387151866219/2500000000000000 : ℝ) ^ (41/8 : ℝ) := by
    have hpowers : (13103434139459441317/10000000000000000000 : ℝ)^8 ≤ (2635387151866219/2500000000000000 : ℝ)^41 := by
      have hnat : (13103434139459441317 : ℕ)^8*2500000000000000^41 ≤ 2635387151866219^41*10000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        13103434139459441317 10000000000000000000 2635387151866219 2500000000000000 8 41 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2635387151866219/2500000000000000 : ℝ)) (X := (13103434139459441317/10000000000000000000 : ℝ)) (by norm_num) 41 8 (by norm_num) hpowers
    exact h
  have major_s1_2 : P 2 ≤ ((1 : ℝ)*(X 0 2+X 1 2))+(285459910633867/6952000000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 1 0))+(256088696831009/6952000000000000 : ℝ)*((1 : ℝ)*(X 0 1+X 1 1)) := by
    have hh := chart_majorant (a := (41/8 : ℝ)) (rho := (869/1250 : ℝ)) (alpha := (285459910633867/6952000000000000 : ℝ)) (beta := (256088696831009/6952000000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s1_pow2,s1_corner2a]) (by linarith only [s1_pow2,s1_corner2b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, true]] hX 2 (by
        change ((1 : ℝ)*pair X 2 0) ≤ (869/1250 : ℝ)*((1 : ℝ)*pair X 2 2)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s0_2])
    change lpNorm p (pair X 2) ≤ ((1 : ℝ)*pair X 2 2)+(285459910633867/6952000000000000 : ℝ)*((1 : ℝ)*pair X 2 0)+(256088696831009/6952000000000000 : ℝ)*((1 : ℝ)*pair X 2 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have sp_s1_0 : ((-829650293/5000000000 : ℝ)*X 0 0+(5627568989/10000000000 : ℝ)*X 0 1+(1196522061/2500000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c322055_s1_s1_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_2 : ((4749435809/10000000000 : ℝ)*X 2 0+(2843412189/5000000000 : ℝ)*X 2 1+(-1626963713/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c322055_s1_s1_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_6 : ((79064967/125000000 : ℝ)*X 0 0+(93978431/250000000 : ℝ)*X 0 1+(995548639/5000000000 : ℝ)*X 0 2+(79064967/125000000 : ℝ)*X 1 0+(93978431/250000000 : ℝ)*X 1 1+(995548639/5000000000 : ℝ)*X 1 2+(79064967/125000000 : ℝ)*X 2 0+(93978431/250000000 : ℝ)*X 2 1+(995548639/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c322055_s1_s1_6 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_7 : ((-40025463/312500000 : ℝ)*X 0 0+(4974860519/10000000000 : ℝ)*X 0 1+(5719476007/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c322055_s1_s1_7 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_8 : ((4634377019/10000000000 : ℝ)*X 1 0+(-6207831/625000000 : ℝ)*X 1 1+(335943501/500000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c322055_s1_s1_8 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_9 : ((144264047/312500000 : ℝ)*X 2 0+(6400460863/10000000000 : ℝ)*X 2 1+(-756158341/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c322055_s1_s1_9 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_13 : ((5196498849/10000000000 : ℝ)*X 0 0+(1156561123/2000000000 : ℝ)*X 0 1+(43217817/500000000 : ℝ)*X 0 2+(5196498849/10000000000 : ℝ)*X 1 0+(1156561123/2000000000 : ℝ)*X 1 1+(43217817/500000000 : ℝ)*X 1 2+(5196498849/10000000000 : ℝ)*X 2 0+(1156561123/2000000000 : ℝ)*X 2 1+(43217817/500000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c322055_s1_s1_13 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_14 : ((-321517071/5000000000 : ℝ)*X 0 0+(2624869967/5000000000 : ℝ)*X 0 1+(5866658229/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c322055_s1_s1_14 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_15 : ((4355816881/10000000000 : ℝ)*X 1 0+(-557675013/10000000000 : ℝ)*X 1 1+(1688190113/2500000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c322055_s1_s1_15 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_16 : ((46625931/80000000 : ℝ)*X 2 0+(1061914633/2000000000 : ℝ)*X 2 1+(-304488033/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c322055_s1_s1_16 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_20 : ((381734073/500000000 : ℝ)*X 0 0+(796943243/2500000000 : ℝ)*X 0 1+(191859267/2500000000 : ℝ)*X 0 2+(381734073/500000000 : ℝ)*X 1 0+(796943243/2500000000 : ℝ)*X 1 1+(191859267/2500000000 : ℝ)*X 1 2+(381734073/500000000 : ℝ)*X 2 0+(796943243/2500000000 : ℝ)*X 2 1+(191859267/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c322055_s1_s1_20 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_21 : ((-361739631/5000000000 : ℝ)*X 0 0+(6241812157/10000000000 : ℝ)*X 0 1+(961526163/2000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c322055_s1_s1_21 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_22 : ((115314473/200000000 : ℝ)*X 1 0+(-41174859/5000000000 : ℝ)*X 1 1+(1409880523/2500000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c322055_s1_s1_22 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_23 : ((107756269/250000000 : ℝ)*X 2 0+(256697457/400000000 : ℝ)*X 2 1+(-292894791/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c322055_s1_s1_23 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_27 : ((7713722531/10000000000 : ℝ)*X 0 0+(2159576737/10000000000 : ℝ)*X 0 1+(1869123511/10000000000 : ℝ)*X 0 2+(7713722531/10000000000 : ℝ)*X 1 0+(2159576737/10000000000 : ℝ)*X 1 1+(1869123511/10000000000 : ℝ)*X 1 2+(7713722531/10000000000 : ℝ)*X 2 0+(2159576737/10000000000 : ℝ)*X 2 1+(1869123511/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c322055_s1_s1_27 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have ratio_s1_0 : (0 : ℝ) ≤ ((42029/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(42029/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (15969354423272293060386664773/1786578127000000000000000000000000 : ℝ) := by norm_num
    linear_combination (4704159/1000000000000 : ℝ)*(base19) + (90105265401/250000000000 : ℝ)*(base49) + (1235274620943/250000000000 : ℝ)*(major_s1_0) + (1235274620943/250000000000 : ℝ)*(major_s1_1) + (1235274620943/250000000000 : ℝ)*(major_s1_2) + (753251/31250000000 : ℝ)*(sp_s1_0) + (3093601/1000000000000 : ℝ)*(sp_s1_6) + (3660939547663/500000000000 : ℝ)*(sp_s1_7) + (1830465417399/250000000000 : ℝ)*(sp_s1_8) + (3660899332227/500000000000 : ℝ)*(sp_s1_9) + (2560284218577/1000000000000 : ℝ)*(sp_s1_13) + (20151051/500000000000 : ℝ)*(sp_s1_15) + (6953/2000000000 : ℝ)*(sp_s1_21) + (27002851/250000000000 : ℝ)*(sp_s1_23) + (1280143656089/500000000000 : ℝ)*(f.failure) + (3660953337929/500000000000 : ℝ)*(f.sum) + (847563561806505067/10795034000000000000000000000000 : ℝ)*base62 + (51175572266283/158000000000000000000000000 : ℝ)*base64 + (248215582783487/854037500000000000000000000 : ℝ)*base66 + (26789091477671/158000000000000000000000000 : ℝ)*base69 + (2410066253350923/52298000000000000000000000000 : ℝ)*base70 + (143860707665593/595800000000000000000000000 : ℝ)*base73 + (48002609157573/136646000000000000000000000 : ℝ)*base74 + (4496601583419/13240000000000000000000000 : ℝ)*base76 + (672809076096065549/40706843400000000000000000000000 : ℝ)*base78 + (1/1000000000000 : ℝ)*base82 + (1611/5000000000000000 : ℝ)*base87 + (1611/5000000000000000 : ℝ)*base89 + (1611/5000000000000000 : ℝ)*base91 + hcertificate_margin
  have ratio_s1_1 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(42443/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(42443/100000 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (191778222849719311604822320367/16079203143000000000000000000000000 : ℝ) := by norm_num
    linear_combination (2551603/1000000000000 : ℝ)*(base39) + (254268653213/1000000000000 : ℝ)*(base49) + (957389/1000000000000 : ℝ)*(base60) + (4528051885003/1000000000000 : ℝ)*(major_s1_0) + (4528051885003/1000000000000 : ℝ)*(major_s1_1) + (4528051885003/1000000000000 : ℝ)*(major_s1_2) + (506217/100000000000 : ℝ)*(sp_s1_2) + (6323001/200000000000 : ℝ)*(sp_s1_7) + (85282589/1000000000000 : ℝ)*(sp_s1_8) + (3354902869119/500000000000 : ℝ)*(sp_s1_14) + (3354876035327/500000000000 : ℝ)*(sp_s1_15) + (6709832291073/1000000000000 : ℝ)*(sp_s1_16) + (586553327987/250000000000 : ℝ)*(sp_s1_20) + (49129113/1000000000000 : ℝ)*(sp_s1_27) + (2346262441061/1000000000000 : ℝ)*(f.failure) + (6709837353243/1000000000000 : ℝ)*(f.sum) + (77242692406386833477/474981496000000000000000000000000 : ℝ)*base62 + (2291726395746773/6952000000000000000000000000 : ℝ)*base64 + (1430372541069607/3416150000000000000000000000 : ℝ)*base66 + (2634445997452999/6952000000000000000000000000 : ℝ)*base68 + (775045588653470639/6903336000000000000000000000000 : ℝ)*base70 + (495149498857039/7149600000000000000000000000 : ℝ)*base73 + (521596125689087/1366460000000000000000000000 : ℝ)*base74 + (46794704382929/158880000000000000000000000 : ℝ)*base76 + (37844141082795204253/488482120800000000000000000000000 : ℝ)*base79 + (6239/10000000000000000 : ℝ)*base87 + (6239/10000000000000000 : ℝ)*base89 + (6239/10000000000000000 : ℝ)*base91 + hcertificate_margin
  have ratio_s1_2 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(10647/25000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(10647/25000 : ℝ)*X 1 2) := by
    have hcertificate_margin : (0 : ℝ) ≤ (13598554116757214930378941189/2137416732000000000000000000000000 : ℝ) := by norm_num
    linear_combination (2678229/1000000000000 : ℝ)*(base15) + (20137306127/250000000000 : ℝ)*(base40) + (306447934769/1000000000000 : ℝ)*(base49) + (760931/500000000000 : ℝ)*(base59) + (4694374528759/1000000000000 : ℝ)*(major_s1_0) + (4694374528759/1000000000000 : ℝ)*(major_s1_1) + (4694374528759/1000000000000 : ℝ)*(major_s1_2) + (1863339/1000000000000 : ℝ)*(sp_s1_0) + (1924927/50000000000 : ℝ)*(sp_s1_9) + (14647793/500000000000 : ℝ)*(sp_s1_20) + (6956300631383/1000000000000 : ℝ)*(sp_s1_21) + (6956299816493/1000000000000 : ℝ)*(sp_s1_22) + (6956263996183/1000000000000 : ℝ)*(sp_s1_23) + (304051893311/125000000000 : ℝ)*(sp_s1_27) + (1216222221037/500000000000 : ℝ)*(f.failure) + (3478151247361/500000000000 : ℝ)*(f.sum) + (18562319421115549881/474981496000000000000000000000000 : ℝ)*base62 + (5166271468007831/6952000000000000000000000000 : ℝ)*base65 + (1958094046081377/1708075000000000000000000000 : ℝ)*base67 + (6133547331743453/6952000000000000000000000000 : ℝ)*base69 + (1653644138476543/20856000000000000000000000000 : ℝ)*base71 + (10488295541137/21600000000000000000000000 : ℝ)*base73 + (57093559504649/273292000000000000000000000 : ℝ)*base75 + (56360039857/480000000000000000000000 : ℝ)*base77 + (776106803672435779/1475776800000000000000000000000 : ℝ)*base79 + (1/1000000000000 : ℝ)*base85 + (1937/5000000000000000 : ℝ)*base86 + (1937/5000000000000000 : ℝ)*base88 + (1937/5000000000000000 : ℝ)*base90 + hcertificate_margin
  exact ⟨ratio_s1_0,ratio_s1_1,ratio_s1_2⟩

end HlawkaSchatten.DiagonalCutoff4

theorem solution (p : ℝ) (hpa : (41/8 : ℝ) ≤ p) (hpb : p ≤ (83/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (19299/10000 : ℝ) (167697/100000 : ℝ) (2522/3125 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, true]])
    (hprev0 : (0 : ℝ) ≤ ((8937/12500 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(8937/12500 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(68323/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(68323/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(869/1250 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(869/1250 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((42029/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(42029/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(42443/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(42443/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(10647/25000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(10647/25000 : ℝ)*X 1 2) := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c322055_s1 p hpa hpb X hX hprev0

#print axioms solution
