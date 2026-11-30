-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c316061_s2
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-29T01:07:53.540462+00:00
-- url     : https://prove2.me/submissions/3f9f6ec2-26d3-46a8-87a1-70fe162be806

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
theorem collision_support_c316061_s2_s2_0 (p : ℝ) (hpa : (19/4 : ℝ) ≤ p) (hpb : p ≤ (77/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-83454469/400000000 : ℝ)*x 0 + (223155481/500000000 : ℝ)*x 1 + (2889550163/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (83454469/400000000 : ℝ)^77 ≤ (6915743103443/50000000000000 : ℝ)^61 := by
    have hnat : (83454469 : ℕ)^77*50000000000000^61 ≤ 6915743103443^61*400000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      83454469 400000000 6915743103443 50000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (223155481/500000000 : ℝ)^77 ≤ (36119290210667/100000000000000 : ℝ)^61 := by
    have hnat : (223155481 : ℕ)^77*100000000000000^61 ≤ 36119290210667^61*500000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      223155481 500000000 36119290210667 100000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2889550163/5000000000 : ℝ)^77 ≤ (12512305891739/25000000000000 : ℝ)^61 := by
    have hnat : (2889550163 : ℕ)^77*25000000000000^61 ≤ 12512305891739^61*5000000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2889550163 5000000000 12512305891739 25000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (77/16 : ℝ)) 77 61 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-83454469/400000000 : ℝ), (223155481/500000000 : ℝ), (2889550163/5000000000 : ℝ)] ![(6915743103443/50000000000000 : ℝ), (36119290210667/100000000000000 : ℝ), (12512305891739/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-83454469/400000000 : ℝ)|^77 ≤ (6915743103443/50000000000000 : ℝ)^61
        have hw : |(-83454469/400000000 : ℝ)|=(83454469/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(223155481/500000000 : ℝ)|^77 ≤ (36119290210667/100000000000000 : ℝ)^61
        have hw : |(223155481/500000000 : ℝ)|=(223155481/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2889550163/5000000000 : ℝ)|^77 ≤ (12512305891739/25000000000000 : ℝ)^61
        have hw : |(2889550163/5000000000 : ℝ)|=(2889550163/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c316061_s2_s2_1 (p : ℝ) (hpa : (19/4 : ℝ) ≤ p) (hpb : p ≤ (77/16 : ℝ)) (x : Fin 3 → ℝ) :
    (1165518723/2500000000 : ℝ)*x 0 + (-2127621687/10000000000 : ℝ)*x 1 + (694915741/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1165518723/2500000000 : ℝ)^77 ≤ (596306080591/1562500000000 : ℝ)^61 := by
    have hnat : (1165518723 : ℕ)^77*1562500000000^61 ≤ 596306080591^61*2500000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1165518723 2500000000 596306080591 1562500000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2127621687/10000000000 : ℝ)^77 ≤ (14177655432549/100000000000000 : ℝ)^61 := by
    have hnat : (2127621687 : ℕ)^77*100000000000000^61 ≤ 14177655432549^61*10000000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2127621687 10000000000 14177655432549 100000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (694915741/1250000000 : ℝ)^77 ≤ (9531751079497/20000000000000 : ℝ)^61 := by
    have hnat : (694915741 : ℕ)^77*20000000000000^61 ≤ 9531751079497^61*1250000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      694915741 1250000000 9531751079497 20000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (77/16 : ℝ)) 77 61 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1165518723/2500000000 : ℝ), (-2127621687/10000000000 : ℝ), (694915741/1250000000 : ℝ)] ![(596306080591/1562500000000 : ℝ), (14177655432549/100000000000000 : ℝ), (9531751079497/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1165518723/2500000000 : ℝ)|^77 ≤ (596306080591/1562500000000 : ℝ)^61
        have hw : |(1165518723/2500000000 : ℝ)|=(1165518723/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2127621687/10000000000 : ℝ)|^77 ≤ (14177655432549/100000000000000 : ℝ)^61
        have hw : |(-2127621687/10000000000 : ℝ)|=(2127621687/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(694915741/1250000000 : ℝ)|^77 ≤ (9531751079497/20000000000000 : ℝ)^61
        have hw : |(694915741/1250000000 : ℝ)|=(694915741/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c316061_s2_s2_2 (p : ℝ) (hpa : (19/4 : ℝ) ≤ p) (hpb : p ≤ (77/16 : ℝ)) (x : Fin 3 → ℝ) :
    (4714389117/10000000000 : ℝ)*x 0 + (1543841003/2500000000 : ℝ)*x 1 + (-599621079/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4714389117/10000000000 : ℝ)^77 ≤ (19352475445441/50000000000000 : ℝ)^61 := by
    have hnat : (4714389117 : ℕ)^77*50000000000000^61 ≤ 19352475445441^61*10000000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4714389117 10000000000 19352475445441 50000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1543841003/2500000000 : ℝ)^77 ≤ (136048698313/250000000000 : ℝ)^61 := by
    have hnat : (1543841003 : ℕ)^77*250000000000^61 ≤ 136048698313^61*2500000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1543841003 2500000000 136048698313 250000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (599621079/5000000000 : ℝ)^77 ≤ (275022790981/4000000000000 : ℝ)^61 := by
    have hnat : (599621079 : ℕ)^77*4000000000000^61 ≤ 275022790981^61*5000000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      599621079 5000000000 275022790981 4000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (77/16 : ℝ)) 77 61 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4714389117/10000000000 : ℝ), (1543841003/2500000000 : ℝ), (-599621079/5000000000 : ℝ)] ![(19352475445441/50000000000000 : ℝ), (136048698313/250000000000 : ℝ), (275022790981/4000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4714389117/10000000000 : ℝ)|^77 ≤ (19352475445441/50000000000000 : ℝ)^61
        have hw : |(4714389117/10000000000 : ℝ)|=(4714389117/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1543841003/2500000000 : ℝ)|^77 ≤ (136048698313/250000000000 : ℝ)^61
        have hw : |(1543841003/2500000000 : ℝ)|=(1543841003/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-599621079/5000000000 : ℝ)|^77 ≤ (275022790981/4000000000000 : ℝ)^61
        have hw : |(-599621079/5000000000 : ℝ)|=(599621079/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c316061_s2_s2_6 (p : ℝ) (hpa : (19/4 : ℝ) ≤ p) (hpb : p ≤ (77/16 : ℝ)) (x : Fin 3 → ℝ) :
    (3074977823/5000000000 : ℝ)*x 0 + (2818527759/10000000000 : ℝ)*x 1 + (340243719/1000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (3074977823/5000000000 : ℝ)^77 ≤ (13534248677669/25000000000000 : ℝ)^61 := by
    have hnat : (3074977823 : ℕ)^77*25000000000000^61 ≤ 13534248677669^61*5000000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3074977823 5000000000 13534248677669 25000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2818527759/10000000000 : ℝ)^77 ≤ (20219288769469/100000000000000 : ℝ)^61 := by
    have hnat : (2818527759 : ℕ)^77*100000000000000^61 ≤ 20219288769469^61*10000000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2818527759 10000000000 20219288769469 100000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (340243719/1000000000 : ℝ)^77 ≤ (25643716504301/100000000000000 : ℝ)^61 := by
    have hnat : (340243719 : ℕ)^77*100000000000000^61 ≤ 25643716504301^61*1000000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      340243719 1000000000 25643716504301 100000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (77/16 : ℝ)) 77 61 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(3074977823/5000000000 : ℝ), (2818527759/10000000000 : ℝ), (340243719/1000000000 : ℝ)] ![(13534248677669/25000000000000 : ℝ), (20219288769469/100000000000000 : ℝ), (25643716504301/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(3074977823/5000000000 : ℝ)|^77 ≤ (13534248677669/25000000000000 : ℝ)^61
        have hw : |(3074977823/5000000000 : ℝ)|=(3074977823/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2818527759/10000000000 : ℝ)|^77 ≤ (20219288769469/100000000000000 : ℝ)^61
        have hw : |(2818527759/10000000000 : ℝ)|=(2818527759/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(340243719/1000000000 : ℝ)|^77 ≤ (25643716504301/100000000000000 : ℝ)^61
        have hw : |(340243719/1000000000 : ℝ)|=(340243719/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c316061_s2_s2_7 (p : ℝ) (hpa : (19/4 : ℝ) ≤ p) (hpb : p ≤ (77/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-2108169713/10000000000 : ℝ)*x 0 + (4010527943/10000000000 : ℝ)*x 1 + (6176018969/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2108169713/10000000000 : ℝ)^77 ≤ (3503558185271/25000000000000 : ℝ)^61 := by
    have hnat : (2108169713 : ℕ)^77*25000000000000^61 ≤ 3503558185271^61*10000000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2108169713 10000000000 3503558185271 25000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4010527943/10000000000 : ℝ)^77 ≤ (31559002204047/100000000000000 : ℝ)^61 := by
    have hnat : (4010527943 : ℕ)^77*100000000000000^61 ≤ 31559002204047^61*10000000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4010527943 10000000000 31559002204047 100000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (6176018969/10000000000 : ℝ)^77 ≤ (27213382514731/50000000000000 : ℝ)^61 := by
    have hnat : (6176018969 : ℕ)^77*50000000000000^61 ≤ 27213382514731^61*10000000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6176018969 10000000000 27213382514731 50000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (77/16 : ℝ)) 77 61 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-2108169713/10000000000 : ℝ), (4010527943/10000000000 : ℝ), (6176018969/10000000000 : ℝ)] ![(3503558185271/25000000000000 : ℝ), (31559002204047/100000000000000 : ℝ), (27213382514731/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-2108169713/10000000000 : ℝ)|^77 ≤ (3503558185271/25000000000000 : ℝ)^61
        have hw : |(-2108169713/10000000000 : ℝ)|=(2108169713/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4010527943/10000000000 : ℝ)|^77 ≤ (31559002204047/100000000000000 : ℝ)^61
        have hw : |(4010527943/10000000000 : ℝ)|=(4010527943/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(6176018969/10000000000 : ℝ)|^77 ≤ (27213382514731/50000000000000 : ℝ)^61
        have hw : |(6176018969/10000000000 : ℝ)|=(6176018969/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c316061_s2_s2_8 (p : ℝ) (hpa : (19/4 : ℝ) ≤ p) (hpb : p ≤ (77/16 : ℝ)) (x : Fin 3 → ℝ) :
    (2188796559/5000000000 : ℝ)*x 0 + (-1696409169/10000000000 : ℝ)*x 1 + (1229323057/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2188796559/5000000000 : ℝ)^77 ≤ (35247896205299/100000000000000 : ℝ)^61 := by
    have hnat : (2188796559 : ℕ)^77*100000000000000^61 ≤ 35247896205299^61*5000000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2188796559 5000000000 35247896205299 100000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1696409169/10000000000 : ℝ)^77 ≤ (10652223735431/100000000000000 : ℝ)^61 := by
    have hnat : (1696409169 : ℕ)^77*100000000000000^61 ≤ 10652223735431^61*10000000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1696409169 10000000000 10652223735431 100000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1229323057/2000000000 : ℝ)^77 ≤ (54099880048411/100000000000000 : ℝ)^61 := by
    have hnat : (1229323057 : ℕ)^77*100000000000000^61 ≤ 54099880048411^61*2000000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1229323057 2000000000 54099880048411 100000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (77/16 : ℝ)) 77 61 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2188796559/5000000000 : ℝ), (-1696409169/10000000000 : ℝ), (1229323057/2000000000 : ℝ)] ![(35247896205299/100000000000000 : ℝ), (10652223735431/100000000000000 : ℝ), (54099880048411/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2188796559/5000000000 : ℝ)|^77 ≤ (35247896205299/100000000000000 : ℝ)^61
        have hw : |(2188796559/5000000000 : ℝ)|=(2188796559/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1696409169/10000000000 : ℝ)|^77 ≤ (10652223735431/100000000000000 : ℝ)^61
        have hw : |(-1696409169/10000000000 : ℝ)|=(1696409169/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1229323057/2000000000 : ℝ)|^77 ≤ (54099880048411/100000000000000 : ℝ)^61
        have hw : |(1229323057/2000000000 : ℝ)|=(1229323057/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c316061_s2_s2_9 (p : ℝ) (hpa : (19/4 : ℝ) ≤ p) (hpb : p ≤ (77/16 : ℝ)) (x : Fin 3 → ℝ) :
    (4430133657/10000000000 : ℝ)*x 0 + (1353668957/2000000000 : ℝ)*x 1 + (-160339721/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4430133657/10000000000 : ℝ)^77 ≤ (35782749016691/100000000000000 : ℝ)^61 := by
    have hnat : (4430133657 : ℕ)^77*100000000000000^61 ≤ 35782749016691^61*10000000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4430133657 10000000000 35782749016691 100000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1353668957/2000000000 : ℝ)^77 ≤ (61096855742663/100000000000000 : ℝ)^61 := by
    have hnat : (1353668957 : ℕ)^77*100000000000000^61 ≤ 61096855742663^61*2000000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1353668957 2000000000 61096855742663 100000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (160339721/2500000000 : ℝ)^77 ≤ (312039522067/10000000000000 : ℝ)^61 := by
    have hnat : (160339721 : ℕ)^77*10000000000000^61 ≤ 312039522067^61*2500000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      160339721 2500000000 312039522067 10000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (77/16 : ℝ)) 77 61 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4430133657/10000000000 : ℝ), (1353668957/2000000000 : ℝ), (-160339721/2500000000 : ℝ)] ![(35782749016691/100000000000000 : ℝ), (61096855742663/100000000000000 : ℝ), (312039522067/10000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4430133657/10000000000 : ℝ)|^77 ≤ (35782749016691/100000000000000 : ℝ)^61
        have hw : |(4430133657/10000000000 : ℝ)|=(4430133657/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1353668957/2000000000 : ℝ)|^77 ≤ (61096855742663/100000000000000 : ℝ)^61
        have hw : |(1353668957/2000000000 : ℝ)|=(1353668957/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-160339721/2500000000 : ℝ)|^77 ≤ (312039522067/10000000000000 : ℝ)^61
        have hw : |(-160339721/2500000000 : ℝ)|=(160339721/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c316061_s2_s2_13 (p : ℝ) (hpa : (19/4 : ℝ) ≤ p) (hpb : p ≤ (77/16 : ℝ)) (x : Fin 3 → ℝ) :
    (309117927/500000000 : ℝ)*x 0 + (740012457/2000000000 : ℝ)*x 1 + (2456221417/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (309117927/500000000 : ℝ)^77 ≤ (54497296527359/100000000000000 : ℝ)^61 := by
    have hnat : (309117927 : ℕ)^77*100000000000000^61 ≤ 54497296527359^61*500000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      309117927 500000000 54497296527359 100000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (740012457/2000000000 : ℝ)^77 ≤ (3563382158769/12500000000000 : ℝ)^61 := by
    have hnat : (740012457 : ℕ)^77*12500000000000^61 ≤ 3563382158769^61*2000000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      740012457 2000000000 3563382158769 12500000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2456221417/10000000000 : ℝ)^77 ≤ (424891154691/2500000000000 : ℝ)^61 := by
    have hnat : (2456221417 : ℕ)^77*2500000000000^61 ≤ 424891154691^61*10000000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2456221417 10000000000 424891154691 2500000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (77/16 : ℝ)) 77 61 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(309117927/500000000 : ℝ), (740012457/2000000000 : ℝ), (2456221417/10000000000 : ℝ)] ![(54497296527359/100000000000000 : ℝ), (3563382158769/12500000000000 : ℝ), (424891154691/2500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(309117927/500000000 : ℝ)|^77 ≤ (54497296527359/100000000000000 : ℝ)^61
        have hw : |(309117927/500000000 : ℝ)|=(309117927/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(740012457/2000000000 : ℝ)|^77 ≤ (3563382158769/12500000000000 : ℝ)^61
        have hw : |(740012457/2000000000 : ℝ)|=(740012457/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2456221417/10000000000 : ℝ)|^77 ≤ (424891154691/2500000000000 : ℝ)^61
        have hw : |(2456221417/10000000000 : ℝ)|=(2456221417/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c316061_s2_s2_14 (p : ℝ) (hpa : (19/4 : ℝ) ≤ p) (hpb : p ≤ (77/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-41938421/312500000 : ℝ)*x 0 + (1153445989/2500000000 : ℝ)*x 1 + (964769/1562500 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (41938421/312500000 : ℝ)^77 ≤ (3962308937099/50000000000000 : ℝ)^61 := by
    have hnat : (41938421 : ℕ)^77*50000000000000^61 ≤ 3962308937099^61*312500000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      41938421 312500000 3962308937099 50000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1153445989/2500000000 : ℝ)^77 ≤ (294259948663/781250000000 : ℝ)^61 := by
    have hnat : (1153445989 : ℕ)^77*781250000000^61 ≤ 294259948663^61*2500000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1153445989 2500000000 294259948663 781250000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (964769/1562500 : ℝ)^77 ≤ (27205054340109/50000000000000 : ℝ)^61 := by
    have hnat : (964769 : ℕ)^77*50000000000000^61 ≤ 27205054340109^61*1562500^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      964769 1562500 27205054340109 50000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (77/16 : ℝ)) 77 61 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-41938421/312500000 : ℝ), (1153445989/2500000000 : ℝ), (964769/1562500 : ℝ)] ![(3962308937099/50000000000000 : ℝ), (294259948663/781250000000 : ℝ), (27205054340109/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-41938421/312500000 : ℝ)|^77 ≤ (3962308937099/50000000000000 : ℝ)^61
        have hw : |(-41938421/312500000 : ℝ)|=(41938421/312500000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1153445989/2500000000 : ℝ)|^77 ≤ (294259948663/781250000000 : ℝ)^61
        have hw : |(1153445989/2500000000 : ℝ)|=(1153445989/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(964769/1562500 : ℝ)|^77 ≤ (27205054340109/50000000000000 : ℝ)^61
        have hw : |(964769/1562500 : ℝ)|=(964769/1562500 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c316061_s2_s2_15 (p : ℝ) (hpa : (19/4 : ℝ) ≤ p) (hpb : p ≤ (77/16 : ℝ)) (x : Fin 3 → ℝ) :
    (26739889/62500000 : ℝ)*x 0 + (-364821783/2000000000 : ℝ)*x 1 + (3072558371/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (26739889/62500000 : ℝ)^77 ≤ (34242544650333/100000000000000 : ℝ)^61 := by
    have hnat : (26739889 : ℕ)^77*100000000000000^61 ≤ 34242544650333^61*62500000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      26739889 62500000 34242544650333 100000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (364821783/2000000000 : ℝ)^77 ≤ (145927797931/1250000000000 : ℝ)^61 := by
    have hnat : (364821783 : ℕ)^77*1250000000000^61 ≤ 145927797931^61*2000000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      364821783 2000000000 145927797931 1250000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3072558371/5000000000 : ℝ)^77 ≤ (27041615747897/50000000000000 : ℝ)^61 := by
    have hnat : (3072558371 : ℕ)^77*50000000000000^61 ≤ 27041615747897^61*5000000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3072558371 5000000000 27041615747897 50000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (77/16 : ℝ)) 77 61 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(26739889/62500000 : ℝ), (-364821783/2000000000 : ℝ), (3072558371/5000000000 : ℝ)] ![(34242544650333/100000000000000 : ℝ), (145927797931/1250000000000 : ℝ), (27041615747897/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(26739889/62500000 : ℝ)|^77 ≤ (34242544650333/100000000000000 : ℝ)^61
        have hw : |(26739889/62500000 : ℝ)|=(26739889/62500000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-364821783/2000000000 : ℝ)|^77 ≤ (145927797931/1250000000000 : ℝ)^61
        have hw : |(-364821783/2000000000 : ℝ)|=(364821783/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(3072558371/5000000000 : ℝ)|^77 ≤ (27041615747897/50000000000000 : ℝ)^61
        have hw : |(3072558371/5000000000 : ℝ)|=(3072558371/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c316061_s2_s2_16 (p : ℝ) (hpa : (19/4 : ℝ) ≤ p) (hpb : p ≤ (77/16 : ℝ)) (x : Fin 3 → ℝ) :
    (5488313157/10000000000 : ℝ)*x 0 + (5772658561/10000000000 : ℝ)*x 1 + (-642856331/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5488313157/10000000000 : ℝ)^77 ≤ (23445796369933/50000000000000 : ℝ)^61 := by
    have hnat : (5488313157 : ℕ)^77*50000000000000^61 ≤ 23445796369933^61*10000000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5488313157 10000000000 23445796369933 50000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5772658561/10000000000 : ℝ)^77 ≤ (49978812752417/100000000000000 : ℝ)^61 := by
    have hnat : (5772658561 : ℕ)^77*100000000000000^61 ≤ 49978812752417^61*10000000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5772658561 10000000000 49978812752417 100000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (642856331/10000000000 : ℝ)^77 ≤ (3129594498291/100000000000000 : ℝ)^61 := by
    have hnat : (642856331 : ℕ)^77*100000000000000^61 ≤ 3129594498291^61*10000000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      642856331 10000000000 3129594498291 100000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (77/16 : ℝ)) 77 61 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5488313157/10000000000 : ℝ), (5772658561/10000000000 : ℝ), (-642856331/10000000000 : ℝ)] ![(23445796369933/50000000000000 : ℝ), (49978812752417/100000000000000 : ℝ), (3129594498291/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5488313157/10000000000 : ℝ)|^77 ≤ (23445796369933/50000000000000 : ℝ)^61
        have hw : |(5488313157/10000000000 : ℝ)|=(5488313157/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5772658561/10000000000 : ℝ)|^77 ≤ (49978812752417/100000000000000 : ℝ)^61
        have hw : |(5772658561/10000000000 : ℝ)|=(5772658561/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-642856331/10000000000 : ℝ)|^77 ≤ (3129594498291/100000000000000 : ℝ)^61
        have hw : |(-642856331/10000000000 : ℝ)|=(642856331/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c316061_s2_s2_20 (p : ℝ) (hpa : (19/4 : ℝ) ≤ p) (hpb : p ≤ (77/16 : ℝ)) (x : Fin 3 → ℝ) :
    (7178139149/10000000000 : ℝ)*x 0 + (247595943/1000000000 : ℝ)*x 1 + (1230017099/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (7178139149/10000000000 : ℝ)^77 ≤ (8225352301033/12500000000000 : ℝ)^61 := by
    have hnat : (7178139149 : ℕ)^77*12500000000000^61 ≤ 8225352301033^61*10000000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      7178139149 10000000000 8225352301033 12500000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (247595943/1000000000 : ℝ)^77 ≤ (17168226418851/100000000000000 : ℝ)^61 := by
    have hnat : (247595943 : ℕ)^77*100000000000000^61 ≤ 17168226418851^61*1000000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      247595943 1000000000 17168226418851 100000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1230017099/5000000000 : ℝ)^77 ≤ (4257238791059/25000000000000 : ℝ)^61 := by
    have hnat : (1230017099 : ℕ)^77*25000000000000^61 ≤ 4257238791059^61*5000000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1230017099 5000000000 4257238791059 25000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (77/16 : ℝ)) 77 61 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(7178139149/10000000000 : ℝ), (247595943/1000000000 : ℝ), (1230017099/5000000000 : ℝ)] ![(8225352301033/12500000000000 : ℝ), (17168226418851/100000000000000 : ℝ), (4257238791059/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(7178139149/10000000000 : ℝ)|^77 ≤ (8225352301033/12500000000000 : ℝ)^61
        have hw : |(7178139149/10000000000 : ℝ)|=(7178139149/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(247595943/1000000000 : ℝ)|^77 ≤ (17168226418851/100000000000000 : ℝ)^61
        have hw : |(247595943/1000000000 : ℝ)|=(247595943/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1230017099/5000000000 : ℝ)|^77 ≤ (4257238791059/25000000000000 : ℝ)^61
        have hw : |(1230017099/5000000000 : ℝ)|=(1230017099/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c316061_s2_s2_21 (p : ℝ) (hpa : (19/4 : ℝ) ≤ p) (hpb : p ≤ (77/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-1330522087/10000000000 : ℝ)*x 0 + (5005333903/10000000000 : ℝ)*x 1 + (5812706971/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1330522087/10000000000 : ℝ)^77 ≤ (7838940900277/100000000000000 : ℝ)^61 := by
    have hnat : (1330522087 : ℕ)^77*100000000000000^61 ≤ 7838940900277^61*10000000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1330522087 10000000000 7838940900277 100000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5005333903/10000000000 : ℝ)^77 ≤ (20872084628821/50000000000000 : ℝ)^61 := by
    have hnat : (5005333903 : ℕ)^77*50000000000000^61 ≤ 20872084628821^61*10000000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5005333903 10000000000 20872084628821 50000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5812706971/10000000000 : ℝ)^77 ≤ (12604222456307/25000000000000 : ℝ)^61 := by
    have hnat : (5812706971 : ℕ)^77*25000000000000^61 ≤ 12604222456307^61*10000000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5812706971 10000000000 12604222456307 25000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (77/16 : ℝ)) 77 61 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1330522087/10000000000 : ℝ), (5005333903/10000000000 : ℝ), (5812706971/10000000000 : ℝ)] ![(7838940900277/100000000000000 : ℝ), (20872084628821/50000000000000 : ℝ), (12604222456307/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1330522087/10000000000 : ℝ)|^77 ≤ (7838940900277/100000000000000 : ℝ)^61
        have hw : |(-1330522087/10000000000 : ℝ)|=(1330522087/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5005333903/10000000000 : ℝ)|^77 ≤ (20872084628821/50000000000000 : ℝ)^61
        have hw : |(5005333903/10000000000 : ℝ)|=(5005333903/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5812706971/10000000000 : ℝ)|^77 ≤ (12604222456307/25000000000000 : ℝ)^61
        have hw : |(5812706971/10000000000 : ℝ)|=(5812706971/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c316061_s2_s2_22 (p : ℝ) (hpa : (19/4 : ℝ) ≤ p) (hpb : p ≤ (77/16 : ℝ)) (x : Fin 3 → ℝ) :
    (136181999/250000000 : ℝ)*x 0 + (-1371893173/10000000000 : ℝ)*x 1 + (1069958803/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (136181999/250000000 : ℝ)^77 ≤ (46449487648473/100000000000000 : ℝ)^61 := by
    have hnat : (136181999 : ℕ)^77*100000000000000^61 ≤ 46449487648473^61*250000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      136181999 250000000 46449487648473 100000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1371893173/10000000000 : ℝ)^77 ≤ (4073930870457/50000000000000 : ℝ)^61 := by
    have hnat : (1371893173 : ℕ)^77*50000000000000^61 ≤ 4073930870457^61*10000000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1371893173 10000000000 4073930870457 50000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1069958803/2000000000 : ℝ)^77 ≤ (22701325296599/50000000000000 : ℝ)^61 := by
    have hnat : (1069958803 : ℕ)^77*50000000000000^61 ≤ 22701325296599^61*2000000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1069958803 2000000000 22701325296599 50000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (77/16 : ℝ)) 77 61 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(136181999/250000000 : ℝ), (-1371893173/10000000000 : ℝ), (1069958803/2000000000 : ℝ)] ![(46449487648473/100000000000000 : ℝ), (4073930870457/50000000000000 : ℝ), (22701325296599/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(136181999/250000000 : ℝ)|^77 ≤ (46449487648473/100000000000000 : ℝ)^61
        have hw : |(136181999/250000000 : ℝ)|=(136181999/250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1371893173/10000000000 : ℝ)|^77 ≤ (4073930870457/50000000000000 : ℝ)^61
        have hw : |(-1371893173/10000000000 : ℝ)|=(1371893173/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1069958803/2000000000 : ℝ)|^77 ≤ (22701325296599/50000000000000 : ℝ)^61
        have hw : |(1069958803/2000000000 : ℝ)|=(1069958803/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c316061_s2_s2_23 (p : ℝ) (hpa : (19/4 : ℝ) ≤ p) (hpb : p ≤ (77/16 : ℝ)) (x : Fin 3 → ℝ) :
    (4245407871/10000000000 : ℝ)*x 0 + (6685379269/10000000000 : ℝ)*x 1 + (-66727313/625000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4245407871/10000000000 : ℝ)^77 ≤ (6781948856519/20000000000000 : ℝ)^61 := by
    have hnat : (4245407871 : ℕ)^77*20000000000000^61 ≤ 6781948856519^61*10000000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4245407871 10000000000 6781948856519 20000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (6685379269/10000000000 : ℝ)^77 ≤ (7519128144611/12500000000000 : ℝ)^61 := by
    have hnat : (6685379269 : ℕ)^77*12500000000000^61 ≤ 7519128144611^61*10000000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6685379269 10000000000 7519128144611 12500000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (66727313/625000000 : ℝ)^77 ≤ (5937230546319/100000000000000 : ℝ)^61 := by
    have hnat : (66727313 : ℕ)^77*100000000000000^61 ≤ 5937230546319^61*625000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      66727313 625000000 5937230546319 100000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (77/16 : ℝ)) 77 61 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4245407871/10000000000 : ℝ), (6685379269/10000000000 : ℝ), (-66727313/625000000 : ℝ)] ![(6781948856519/20000000000000 : ℝ), (7519128144611/12500000000000 : ℝ), (5937230546319/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4245407871/10000000000 : ℝ)|^77 ≤ (6781948856519/20000000000000 : ℝ)^61
        have hw : |(4245407871/10000000000 : ℝ)|=(4245407871/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(6685379269/10000000000 : ℝ)|^77 ≤ (7519128144611/12500000000000 : ℝ)^61
        have hw : |(6685379269/10000000000 : ℝ)|=(6685379269/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-66727313/625000000 : ℝ)|^77 ≤ (5937230546319/100000000000000 : ℝ)^61
        have hw : |(-66727313/625000000 : ℝ)|=(66727313/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c316061_s2_s2_27 (p : ℝ) (hpa : (19/4 : ℝ) ≤ p) (hpb : p ≤ (77/16 : ℝ)) (x : Fin 3 → ℝ) :
    (924473543/1250000000 : ℝ)*x 0 + (441047887/2000000000 : ℝ)*x 1 + (76181807/312500000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (924473543/1250000000 : ℝ)^77 ≤ (68331309820987/100000000000000 : ℝ)^61 := by
    have hnat : (924473543 : ℕ)^77*100000000000000^61 ≤ 68331309820987^61*1250000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      924473543 1250000000 68331309820987 100000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (441047887/2000000000 : ℝ)^77 ≤ (14833629323899/100000000000000 : ℝ)^61 := by
    have hnat : (441047887 : ℕ)^77*100000000000000^61 ≤ 14833629323899^61*2000000000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      441047887 2000000000 14833629323899 100000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (76181807/312500000 : ℝ)^77 ≤ (4208765209417/25000000000000 : ℝ)^61 := by
    have hnat : (76181807 : ℕ)^77*25000000000000^61 ≤ 4208765209417^61*312500000^77 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      76181807 312500000 4208765209417 25000000000000 77 61 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (77/16 : ℝ)) 77 61 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(924473543/1250000000 : ℝ), (441047887/2000000000 : ℝ), (76181807/312500000 : ℝ)] ![(68331309820987/100000000000000 : ℝ), (14833629323899/100000000000000 : ℝ), (4208765209417/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(924473543/1250000000 : ℝ)|^77 ≤ (68331309820987/100000000000000 : ℝ)^61
        have hw : |(924473543/1250000000 : ℝ)|=(924473543/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(441047887/2000000000 : ℝ)|^77 ≤ (14833629323899/100000000000000 : ℝ)^61
        have hw : |(441047887/2000000000 : ℝ)|=(441047887/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(76181807/312500000 : ℝ)|^77 ≤ (4208765209417/25000000000000 : ℝ)^61
        have hw : |(76181807/312500000 : ℝ)|=(76181807/312500000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_c316061_s2 (p : ℝ) (hpa : (19/4 : ℝ) ≤ p) (hpb : p ≤ (77/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (177257/100000 : ℝ) (173433/100000 : ℝ) (1587/2000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, false, true]])
    (hprev1 : (0 : ℝ) ≤ ((11029/20000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(11029/20000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(58173/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(58173/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(13281/25000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(13281/25000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((13229/50000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(13229/50000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(6443/20000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(6443/20000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(1477/5000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(1477/5000 : ℝ)*X 1 2) := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : RawLinearData _ _ X N P T := raw_linear_data (by linarith : (1 : ℝ) ≤ p) X hX.raw
  have bounds := raw_linear_data_bounds f (by norm_num)
  have main0 : (1587/2000 : ℝ)*P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.main 0
    change (1587/2000 : ℝ)*P 0 ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order0 : 0 ≤ ((1 : ℝ)*(X 1 2+X 2 2)) ∧ ((1 : ℝ)*(X 1 2+X 2 2)) ≤ ((1 : ℝ)*(X 1 1+X 2 1)) ∧ ((1 : ℝ)*(X 1 1+X 2 1)) ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.ordered 0
    change 0 ≤ ((1 : ℝ)*pair X 0 2) ∧ ((1 : ℝ)*pair X 0 2) ≤ ((1 : ℝ)*pair X 0 1) ∧ ((1 : ℝ)*pair X 0 1) ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main1 : (1587/2000 : ℝ)*P 1 ≤ ((1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.main 1
    change (1587/2000 : ℝ)*P 1 ≤ ((1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order1 : 0 ≤ ((1 : ℝ)*(X 0 2+X 2 2)) ∧ ((1 : ℝ)*(X 0 2+X 2 2)) ≤ ((1 : ℝ)*(X 0 0+X 2 0)) ∧ ((1 : ℝ)*(X 0 0+X 2 0)) ≤ ((1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.ordered 1
    change 0 ≤ ((1 : ℝ)*pair X 1 2) ∧ ((1 : ℝ)*pair X 1 2) ≤ ((1 : ℝ)*pair X 1 0) ∧ ((1 : ℝ)*pair X 1 0) ≤ ((1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main2 : (1587/2000 : ℝ)*P 2 ≤ ((1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.main 2
    change (1587/2000 : ℝ)*P 2 ≤ ((1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order2 : 0 ≤ ((-1 : ℝ)*(X 0 1+X 1 1)) ∧ ((-1 : ℝ)*(X 0 1+X 1 1)) ≤ ((1 : ℝ)*(X 0 0+X 1 0)) ∧ ((1 : ℝ)*(X 0 0+X 1 0)) ≤ ((1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.ordered 2
    change 0 ≤ ((-1 : ℝ)*pair X 2 1) ∧ ((-1 : ℝ)*pair X 2 1) ≤ ((1 : ℝ)*pair X 2 0) ∧ ((1 : ℝ)*pair X 2 0) ≤ ((1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have base15 : ((1 : ℝ)*X 1 0+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    linarith only [(f.coord 1 0).2]
  have base39 : ((-1 : ℝ)*X 1 2+(-1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order0.1]
  have base40 : ((-1 : ℝ)*X 1 1+(1 : ℝ)*X 1 2+(-1 : ℝ)*X 2 1+(1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order0.2.1]
  have base49 : ((-1 : ℝ)*X 0 2+(-1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order1.1]
  have base50 : ((-1 : ℝ)*X 0 0+(1 : ℝ)*X 0 2+(-1 : ℝ)*X 2 0+(1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order1.2.1]
  have base59 : ((1 : ℝ)*X 0 1+(1 : ℝ)*X 1 1) ≤ (0 : ℝ) := by
    linarith only [order2.1]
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
  have s2_pow0 : (11029/20000 : ℝ) ^ (19/4 : ℝ) ≤ (5917716696839011089/100000000000000000000 : ℝ) := by
    have hpowers : (11029/20000 : ℝ)^19 ≤ (5917716696839011089/100000000000000000000 : ℝ)^4 := by
      have hnat : (11029 : ℕ)^19*100000000000000000000^4 ≤ 5917716696839011089^4*20000^19 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        11029 20000 5917716696839011089 100000000000000000000 19 4 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (11029/20000 : ℝ)) (X := (5917716696839011089/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 19 4 (by norm_num) hpowers
    exact h
  have s2_corner0a : (105917716696839011089/100000000000000000000 : ℝ) ≤ (5060885990340061/5000000000000000 : ℝ) ^ (19/4 : ℝ) := by
    have hpowers : (105917716696839011089/100000000000000000000 : ℝ)^4 ≤ (5060885990340061/5000000000000000 : ℝ)^19 := by
      have hnat : (105917716696839011089 : ℕ)^4*5000000000000000^19 ≤ 5060885990340061^19*100000000000000000000^4 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        105917716696839011089 100000000000000000000 5060885990340061 5000000000000000 4 19 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5060885990340061/5000000000000000 : ℝ)) (X := (105917716696839011089/100000000000000000000 : ℝ)) (by norm_num) 19 4 (by norm_num) hpowers
    exact h
  have s2_corner0b : (55917716696839011089/50000000000000000000 : ℝ) ≤ (1279785721315859/1250000000000000 : ℝ) ^ (19/4 : ℝ) := by
    have hpowers : (55917716696839011089/50000000000000000000 : ℝ)^4 ≤ (1279785721315859/1250000000000000 : ℝ)^19 := by
      have hnat : (55917716696839011089 : ℕ)^4*1250000000000000^19 ≤ 1279785721315859^19*50000000000000000000^4 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        55917716696839011089 50000000000000000000 1279785721315859 1250000000000000 4 19 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (1279785721315859/1250000000000000 : ℝ)) (X := (55917716696839011089/50000000000000000000 : ℝ)) (by norm_num) 19 4 (by norm_num) hpowers
    exact h
  have major_s2_0 : P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0))+(60885990340061/2757250000000000 : ℝ)*((1 : ℝ)*(X 1 1+X 2 1))+(466055159387/22058000000000 : ℝ)*((1 : ℝ)*(X 1 2+X 2 2)) := by
    have hh := chart_majorant (a := (19/4 : ℝ)) (rho := (11029/20000 : ℝ)) (alpha := (60885990340061/2757250000000000 : ℝ)) (beta := (466055159387/22058000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s2_pow0,s2_corner0a]) (by linarith only [s2_pow0,s2_corner0b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, false, true]] hX 0 (by
        change ((1 : ℝ)*pair X 0 1) ≤ (11029/20000 : ℝ)*((1 : ℝ)*pair X 0 0)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s1_0])
    change lpNorm p (pair X 0) ≤ ((1 : ℝ)*pair X 0 0)+(60885990340061/2757250000000000 : ℝ)*((1 : ℝ)*pair X 0 1)+(466055159387/22058000000000 : ℝ)*((1 : ℝ)*pair X 0 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s2_pow1 : (58173/100000 : ℝ) ^ (19/4 : ℝ) ≤ (7628285523346182967/100000000000000000000 : ℝ) := by
    have hpowers : (58173/100000 : ℝ)^19 ≤ (7628285523346182967/100000000000000000000 : ℝ)^4 := by
      have hnat : (58173 : ℕ)^19*100000000000000000000^4 ≤ 7628285523346182967^4*100000^19 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        58173 100000 7628285523346182967 100000000000000000000 19 4 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (58173/100000 : ℝ)) (X := (7628285523346182967/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 19 4 (by norm_num) hpowers
    exact h
  have s2_corner1a : (107628285523346182967/100000000000000000000 : ℝ) ≤ (2031193732057783/2000000000000000 : ℝ) ^ (19/4 : ℝ) := by
    have hpowers : (107628285523346182967/100000000000000000000 : ℝ)^4 ≤ (2031193732057783/2000000000000000 : ℝ)^19 := by
      have hnat : (107628285523346182967 : ℕ)^4*2000000000000000^19 ≤ 2031193732057783^19*100000000000000000000^4 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        107628285523346182967 100000000000000000000 2031193732057783 2000000000000000 4 19 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2031193732057783/2000000000000000 : ℝ)) (X := (107628285523346182967/100000000000000000000 : ℝ)) (by norm_num) 19 4 (by norm_num) hpowers
    exact h
  have s2_corner1b : (57628285523346182967/50000000000000000000 : ℝ) ≤ (1030344012211043/1000000000000000 : ℝ) ^ (19/4 : ℝ) := by
    have hpowers : (57628285523346182967/50000000000000000000 : ℝ)^4 ≤ (1030344012211043/1000000000000000 : ℝ)^19 := by
      have hnat : (57628285523346182967 : ℕ)^4*1000000000000000^19 ≤ 1030344012211043^19*50000000000000000000^4 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        57628285523346182967 50000000000000000000 1030344012211043 1000000000000000 4 19 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (1030344012211043/1000000000000000 : ℝ)) (X := (57628285523346182967/50000000000000000000 : ℝ)) (by norm_num) 19 4 (by norm_num) hpowers
    exact h
  have major_s2_1 : P 1 ≤ ((1 : ℝ)*(X 0 1+X 2 1))+(31193732057783/1163460000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 2 0))+(9831430788101/387820000000000 : ℝ)*((1 : ℝ)*(X 0 2+X 2 2)) := by
    have hh := chart_majorant (a := (19/4 : ℝ)) (rho := (58173/100000 : ℝ)) (alpha := (31193732057783/1163460000000000 : ℝ)) (beta := (9831430788101/387820000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s2_pow1,s2_corner1a]) (by linarith only [s2_pow1,s2_corner1b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, false, true]] hX 1 (by
        change ((1 : ℝ)*pair X 1 0) ≤ (58173/100000 : ℝ)*((1 : ℝ)*pair X 1 1)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s1_1])
    change lpNorm p (pair X 1) ≤ ((1 : ℝ)*pair X 1 1)+(31193732057783/1163460000000000 : ℝ)*((1 : ℝ)*pair X 1 0)+(9831430788101/387820000000000 : ℝ)*((1 : ℝ)*pair X 1 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s2_pow2 : (13281/25000 : ℝ) ^ (19/4 : ℝ) ≤ (2477999146535519033/50000000000000000000 : ℝ) := by
    have hpowers : (13281/25000 : ℝ)^19 ≤ (2477999146535519033/50000000000000000000 : ℝ)^4 := by
      have hnat : (13281 : ℕ)^19*50000000000000000000^4 ≤ 2477999146535519033^4*25000^19 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        13281 25000 2477999146535519033 50000000000000000000 19 4 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (13281/25000 : ℝ)) (X := (2477999146535519033/50000000000000000000 : ℝ)) (by norm_num) (by norm_num) 19 4 (by norm_num) hpowers
    exact h
  have s2_corner2a : (52477999146535519033/50000000000000000000 : ℝ) ≤ (10102353980209369/10000000000000000 : ℝ) ^ (19/4 : ℝ) := by
    have hpowers : (52477999146535519033/50000000000000000000 : ℝ)^4 ≤ (10102353980209369/10000000000000000 : ℝ)^19 := by
      have hnat : (52477999146535519033 : ℕ)^4*10000000000000000^19 ≤ 10102353980209369^19*50000000000000000000^4 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        52477999146535519033 50000000000000000000 10102353980209369 10000000000000000 4 19 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10102353980209369/10000000000000000 : ℝ)) (X := (52477999146535519033/50000000000000000000 : ℝ)) (by norm_num) 19 4 (by norm_num) hpowers
    exact h
  have s2_corner2b : (27477999146535519033/25000000000000000000 : ℝ) ≤ (10200960668173629/10000000000000000 : ℝ) ^ (19/4 : ℝ) := by
    have hpowers : (27477999146535519033/25000000000000000000 : ℝ)^4 ≤ (10200960668173629/10000000000000000 : ℝ)^19 := by
      have hnat : (27477999146535519033 : ℕ)^4*10000000000000000^19 ≤ 10200960668173629^19*25000000000000000000^4 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        27477999146535519033 25000000000000000000 10200960668173629 10000000000000000 4 19 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10200960668173629/10000000000000000 : ℝ)) (X := (27477999146535519033/25000000000000000000 : ℝ)) (by norm_num) 19 4 (by norm_num) hpowers
    exact h
  have major_s2_2 : P 2 ≤ ((1 : ℝ)*(X 0 2+X 1 2))+(34117993403123/1770800000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 1 0))+(4930334398213/265620000000000 : ℝ)*((-1 : ℝ)*(X 0 1+X 1 1)) := by
    have hh := chart_majorant (a := (19/4 : ℝ)) (rho := (13281/25000 : ℝ)) (alpha := (34117993403123/1770800000000000 : ℝ)) (beta := (4930334398213/265620000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s2_pow2,s2_corner2a]) (by linarith only [s2_pow2,s2_corner2b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, false, true]] hX 2 (by
        change ((1 : ℝ)*pair X 2 0) ≤ (13281/25000 : ℝ)*((1 : ℝ)*pair X 2 2)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s1_2])
    change lpNorm p (pair X 2) ≤ ((1 : ℝ)*pair X 2 2)+(34117993403123/1770800000000000 : ℝ)*((1 : ℝ)*pair X 2 0)+(4930334398213/265620000000000 : ℝ)*((-1 : ℝ)*pair X 2 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have sp_s2_0 : ((-83454469/400000000 : ℝ)*X 0 0+(223155481/500000000 : ℝ)*X 0 1+(2889550163/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c316061_s2_s2_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_1 : ((1165518723/2500000000 : ℝ)*X 1 0+(-2127621687/10000000000 : ℝ)*X 1 1+(694915741/1250000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c316061_s2_s2_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_2 : ((4714389117/10000000000 : ℝ)*X 2 0+(1543841003/2500000000 : ℝ)*X 2 1+(-599621079/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c316061_s2_s2_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_6 : ((3074977823/5000000000 : ℝ)*X 0 0+(2818527759/10000000000 : ℝ)*X 0 1+(340243719/1000000000 : ℝ)*X 0 2+(3074977823/5000000000 : ℝ)*X 1 0+(2818527759/10000000000 : ℝ)*X 1 1+(340243719/1000000000 : ℝ)*X 1 2+(3074977823/5000000000 : ℝ)*X 2 0+(2818527759/10000000000 : ℝ)*X 2 1+(340243719/1000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c316061_s2_s2_6 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_7 : ((-2108169713/10000000000 : ℝ)*X 0 0+(4010527943/10000000000 : ℝ)*X 0 1+(6176018969/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c316061_s2_s2_7 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_8 : ((2188796559/5000000000 : ℝ)*X 1 0+(-1696409169/10000000000 : ℝ)*X 1 1+(1229323057/2000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c316061_s2_s2_8 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_9 : ((4430133657/10000000000 : ℝ)*X 2 0+(1353668957/2000000000 : ℝ)*X 2 1+(-160339721/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c316061_s2_s2_9 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_13 : ((309117927/500000000 : ℝ)*X 0 0+(740012457/2000000000 : ℝ)*X 0 1+(2456221417/10000000000 : ℝ)*X 0 2+(309117927/500000000 : ℝ)*X 1 0+(740012457/2000000000 : ℝ)*X 1 1+(2456221417/10000000000 : ℝ)*X 1 2+(309117927/500000000 : ℝ)*X 2 0+(740012457/2000000000 : ℝ)*X 2 1+(2456221417/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c316061_s2_s2_13 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_14 : ((-41938421/312500000 : ℝ)*X 0 0+(1153445989/2500000000 : ℝ)*X 0 1+(964769/1562500 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c316061_s2_s2_14 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_15 : ((26739889/62500000 : ℝ)*X 1 0+(-364821783/2000000000 : ℝ)*X 1 1+(3072558371/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c316061_s2_s2_15 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_16 : ((5488313157/10000000000 : ℝ)*X 2 0+(5772658561/10000000000 : ℝ)*X 2 1+(-642856331/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c316061_s2_s2_16 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_20 : ((7178139149/10000000000 : ℝ)*X 0 0+(247595943/1000000000 : ℝ)*X 0 1+(1230017099/5000000000 : ℝ)*X 0 2+(7178139149/10000000000 : ℝ)*X 1 0+(247595943/1000000000 : ℝ)*X 1 1+(1230017099/5000000000 : ℝ)*X 1 2+(7178139149/10000000000 : ℝ)*X 2 0+(247595943/1000000000 : ℝ)*X 2 1+(1230017099/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c316061_s2_s2_20 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_21 : ((-1330522087/10000000000 : ℝ)*X 0 0+(5005333903/10000000000 : ℝ)*X 0 1+(5812706971/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c316061_s2_s2_21 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_22 : ((136181999/250000000 : ℝ)*X 1 0+(-1371893173/10000000000 : ℝ)*X 1 1+(1069958803/2000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c316061_s2_s2_22 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_23 : ((4245407871/10000000000 : ℝ)*X 2 0+(6685379269/10000000000 : ℝ)*X 2 1+(-66727313/625000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c316061_s2_s2_23 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_27 : ((924473543/1250000000 : ℝ)*X 0 0+(441047887/2000000000 : ℝ)*X 0 1+(76181807/312500000 : ℝ)*X 0 2+(924473543/1250000000 : ℝ)*X 1 0+(441047887/2000000000 : ℝ)*X 1 1+(76181807/312500000 : ℝ)*X 1 2+(924473543/1250000000 : ℝ)*X 2 0+(441047887/2000000000 : ℝ)*X 2 1+(76181807/312500000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c316061_s2_s2_27 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have ratio_s2_0 : (0 : ℝ) ≤ ((13229/50000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(13229/50000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (64869525464819715331833949/8584395700000000000000000000000 : ℝ) := by norm_num
    linear_combination (586853/500000000000 : ℝ)*(base50) + (1242036782861/1000000000000 : ℝ)*(base59) + (164171/250000000000 : ℝ)*(base60) + (3154809717649/500000000000 : ℝ)*(major_s2_0) + (3154809717649/500000000000 : ℝ)*(major_s2_1) + (3154809717649/500000000000 : ℝ)*(major_s2_2) + (37345657/1000000000000 : ℝ)*(sp_s2_0) + (23526641/1000000000000 : ℝ)*(sp_s2_6) + (1811922140941/200000000000 : ℝ)*(sp_s2_7) + (9059361841891/1000000000000 : ℝ)*(sp_s2_8) + (1811915761021/200000000000 : ℝ)*(sp_s2_9) + (1779782387347/500000000000 : ℝ)*(sp_s2_13) + (286208471/1000000000000 : ℝ)*(sp_s2_15) + (69245257/1000000000000 : ℝ)*(sp_s2_23) + (711917660267/200000000000 : ℝ)*(f.failure) + (4529824025181/500000000000 : ℝ)*(f.sum) + (30155813828459424731/51506374200000000000000000000000 : ℝ)*base63 + (55925652541379/132810000000000000000000000 : ℝ)*base65 + (218694578287/6059687500000000000000000 : ℝ)*base67 + (428196379672867/885400000000000000000000000 : ℝ)*base69 + (2993799315728266321/4577379656250000000000000000000 : ℝ)*base71 + (2264002477183/22058000000000000000000000 : ℝ)*base72 + (57925531353127/581730000000000000000000000 : ℝ)*base74 + (343467271255397/2757250000000000000000000000 : ℝ)*base76 + (621967510963122483/2138633390000000000000000000000 : ℝ)*base79 + (12381/20000000000000000 : ℝ)*base86 + (12381/20000000000000000 : ℝ)*base88 + (12381/20000000000000000 : ℝ)*base90 + hcertificate_margin
  have ratio_s2_1 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(6443/20000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(6443/20000 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (11061855614769880631480319903633/946773001753000000000000000000000000 : ℝ) := by norm_num
    linear_combination (48819/100000000000 : ℝ)*(base39) + (1762343/1000000000000 : ℝ)*(base49) + (378359641703/500000000000 : ℝ)*(base59) + (6017465390811/1000000000000 : ℝ)*(major_s2_0) + (6017465390811/1000000000000 : ℝ)*(major_s2_1) + (6017465390811/1000000000000 : ℝ)*(major_s2_2) + (6658823/200000000000 : ℝ)*(sp_s2_2) + (1519783/31250000000 : ℝ)*(sp_s2_6) + (71904661/1000000000000 : ℝ)*(sp_s2_7) + (864008614909/100000000000 : ℝ)*(sp_s2_14) + (8640158053751/1000000000000 : ℝ)*(sp_s2_15) + (2160031189909/250000000000 : ℝ)*(sp_s2_16) + (678882665861/200000000000 : ℝ)*(sp_s2_20) + (153435461/500000000000 : ℝ)*(sp_s2_27) + (1697384416641/500000000000 : ℝ)*(f.failure) + (8640158053751/1000000000000 : ℝ)*(f.sum) + (16752547686928518717/34337582800000000000000000000000 : ℝ)*base62 + (37500466089879/88540000000000000000000000 : ℝ)*base64 + (110039764668883/387820000000000000000000000 : ℝ)*base66 + (1259715514112567/1770800000000000000000000000 : ℝ)*base68 + (5989310315077339841/24412691500000000000000000000000 : ℝ)*base70 + (14277931187543/22058000000000000000000000 : ℝ)*base72 + (289893843004401/387820000000000000000000000 : ℝ)*base74 + (1022941189348029/2757250000000000000000000000 : ℝ)*base76 + (1434614236412015527/4277266780000000000000000000000 : ℝ)*base78 + (16263/50000000000000000 : ℝ)*base86 + (16263/50000000000000000 : ℝ)*base88 + (16263/50000000000000000 : ℝ)*base90 + (1/1000000000000 : ℝ)*base93 + hcertificate_margin
  have ratio_s2_2 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(1477/5000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(1477/5000 : ℝ)*X 1 2) := by
    have hcertificate_margin : (0 : ℝ) ≤ (5521074692269965181086417/488253830000000000000000000000 : ℝ) := by norm_num
    linear_combination (1122041/200000000000 : ℝ)*(base15) + (345601080751/1000000000000 : ℝ)*(base40) + (19201292971/25000000000 : ℝ)*(base59) + (55521957999/10000000000 : ℝ)*(major_s2_0) + (55521957999/10000000000 : ℝ)*(major_s2_1) + (55521957999/10000000000 : ℝ)*(major_s2_2) + (1975849/250000000000 : ℝ)*(sp_s2_1) + (686159521/1000000000000 : ℝ)*(sp_s2_2) + (8316387/125000000000 : ℝ)*(sp_s2_9) + (722462837/500000000000 : ℝ)*(sp_s2_20) + (3986051026719/500000000000 : ℝ)*(sp_s2_21) + (7972088539837/1000000000000 : ℝ)*(sp_s2_22) + (398567468141/50000000000 : ℝ)*(sp_s2_23) + (1565420425709/500000000000 : ℝ)*(sp_s2_27) + (783071444273/250000000000 : ℝ)*(f.failure) + (3986051026719/500000000000 : ℝ)*(f.sum) + (381505911610816467/1716879140000000000000000000000 : ℝ)*base63 + (16189761831739/22135000000000000000000000 : ℝ)*base64 + (29815357131053/48477500000000000000000000 : ℝ)*base66 + (10387150252399/17708000000000000000000000 : ℝ)*base68 + (245714789737609489/488253830000000000000000000000 : ℝ)*base70 + (2369138917383/110290000000000000000000000 : ℝ)*base72 + (1221062088647/193910000000000000000000000 : ℝ)*base74 + (21834425849831/55145000000000000000000000 : ℝ)*base76 + (14233084559336233/33416146718750000000000000000 : ℝ)*base79 + (1/1000000000000 : ℝ)*base84 + (839/25000000000000000 : ℝ)*base86 + (839/25000000000000000 : ℝ)*base88 + (839/25000000000000000 : ℝ)*base90 + hcertificate_margin
  exact ⟨ratio_s2_0,ratio_s2_1,ratio_s2_2⟩

end HlawkaSchatten.DiagonalCutoff4

theorem solution (p : ℝ) (hpa : (19/4 : ℝ) ≤ p) (hpb : p ≤ (77/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (177257/100000 : ℝ) (173433/100000 : ℝ) (1587/2000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, false, true]])
    (hprev1 : (0 : ℝ) ≤ ((11029/20000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(11029/20000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(58173/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(58173/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(13281/25000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(13281/25000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((13229/50000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(13229/50000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(6443/20000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(6443/20000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(1477/5000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(1477/5000 : ℝ)*X 1 2) := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c316061_s2 p hpa hpb X hX hprev1

#print axioms solution
