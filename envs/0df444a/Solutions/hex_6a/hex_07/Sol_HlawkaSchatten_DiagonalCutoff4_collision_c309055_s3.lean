-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c309055_s3
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T22:03:10.0658+00:00
-- url     : https://prove2.me/submissions/841257cd-1fa3-4847-a552-9fc33d566c2a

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
theorem collision_support_c309055_s3_s3_0 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ)) (x : Fin 3 → ℝ) :
    (-76364829/400000000 : ℝ)*x 0 + (5776078569/10000000000 : ℝ)*x 1 + (4857617091/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (76364829/400000000 : ℝ)^35 ≤ (5844091329423/50000000000000 : ℝ)^27 := by
    have hnat : (76364829 : ℕ)^35*50000000000000^27 ≤ 5844091329423^27*400000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      76364829 400000000 5844091329423 50000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5776078569/10000000000 : ℝ)^35 ≤ (49091450021373/100000000000000 : ℝ)^27 := by
    have hnat : (5776078569 : ℕ)^35*100000000000000^27 ≤ 49091450021373^27*10000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5776078569 10000000000 49091450021373 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4857617091/10000000000 : ℝ)^35 ≤ (4902545912553/12500000000000 : ℝ)^27 := by
    have hnat : (4857617091 : ℕ)^35*12500000000000^27 ≤ 4902545912553^27*10000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4857617091 10000000000 4902545912553 12500000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (35/8 : ℝ)) 35 27 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-76364829/400000000 : ℝ), (5776078569/10000000000 : ℝ), (4857617091/10000000000 : ℝ)] ![(5844091329423/50000000000000 : ℝ), (49091450021373/100000000000000 : ℝ), (4902545912553/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-76364829/400000000 : ℝ)|^35 ≤ (5844091329423/50000000000000 : ℝ)^27
        have hw : |(-76364829/400000000 : ℝ)|=(76364829/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5776078569/10000000000 : ℝ)|^35 ≤ (49091450021373/100000000000000 : ℝ)^27
        have hw : |(5776078569/10000000000 : ℝ)|=(5776078569/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4857617091/10000000000 : ℝ)|^35 ≤ (4902545912553/12500000000000 : ℝ)^27
        have hw : |(4857617091/10000000000 : ℝ)|=(4857617091/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c309055_s3_s3_6 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ)) (x : Fin 3 → ℝ) :
    (6171206439/10000000000 : ℝ)*x 0 + (157982037/400000000 : ℝ)*x 1 + (623284791/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (6171206439/10000000000 : ℝ)^35 ≤ (5348814101221/10000000000000 : ℝ)^27 := by
    have hnat : (6171206439 : ℕ)^35*10000000000000^27 ≤ 5348814101221^27*10000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6171206439 10000000000 5348814101221 10000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (157982037/400000000 : ℝ)^35 ≤ (29992060331029/100000000000000 : ℝ)^27 := by
    have hnat : (157982037 : ℕ)^35*100000000000000^27 ≤ 29992060331029^27*400000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      157982037 400000000 29992060331029 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (623284791/2500000000 : ℝ)^35 ≤ (64530463439/390625000000 : ℝ)^27 := by
    have hnat : (623284791 : ℕ)^35*390625000000^27 ≤ 64530463439^27*2500000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      623284791 2500000000 64530463439 390625000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (35/8 : ℝ)) 35 27 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(6171206439/10000000000 : ℝ), (157982037/400000000 : ℝ), (623284791/2500000000 : ℝ)] ![(5348814101221/10000000000000 : ℝ), (29992060331029/100000000000000 : ℝ), (64530463439/390625000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(6171206439/10000000000 : ℝ)|^35 ≤ (5348814101221/10000000000000 : ℝ)^27
        have hw : |(6171206439/10000000000 : ℝ)|=(6171206439/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(157982037/400000000 : ℝ)|^35 ≤ (29992060331029/100000000000000 : ℝ)^27
        have hw : |(157982037/400000000 : ℝ)|=(157982037/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(623284791/2500000000 : ℝ)|^35 ≤ (64530463439/390625000000 : ℝ)^27
        have hw : |(623284791/2500000000 : ℝ)|=(623284791/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c309055_s3_s3_7 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ)) (x : Fin 3 → ℝ) :
    (-1420910973/10000000000 : ℝ)*x 0 + (4901858923/10000000000 : ℝ)*x 1 + (3034634791/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1420910973/10000000000 : ℝ)^35 ≤ (7970316541717/100000000000000 : ℝ)^27 := by
    have hnat : (1420910973 : ℕ)^35*100000000000000^27 ≤ 7970316541717^27*10000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1420910973 10000000000 7970316541717 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4901858923/10000000000 : ℝ)^35 ≤ (39684038489253/100000000000000 : ℝ)^27 := by
    have hnat : (4901858923 : ℕ)^35*100000000000000^27 ≤ 39684038489253^27*10000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4901858923 10000000000 39684038489253 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3034634791/5000000000 : ℝ)^35 ≤ (1308641123679/2500000000000 : ℝ)^27 := by
    have hnat : (3034634791 : ℕ)^35*2500000000000^27 ≤ 1308641123679^27*5000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3034634791 5000000000 1308641123679 2500000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (35/8 : ℝ)) 35 27 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1420910973/10000000000 : ℝ), (4901858923/10000000000 : ℝ), (3034634791/5000000000 : ℝ)] ![(7970316541717/100000000000000 : ℝ), (39684038489253/100000000000000 : ℝ), (1308641123679/2500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1420910973/10000000000 : ℝ)|^35 ≤ (7970316541717/100000000000000 : ℝ)^27
        have hw : |(-1420910973/10000000000 : ℝ)|=(1420910973/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4901858923/10000000000 : ℝ)|^35 ≤ (39684038489253/100000000000000 : ℝ)^27
        have hw : |(4901858923/10000000000 : ℝ)|=(4901858923/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(3034634791/5000000000 : ℝ)|^35 ≤ (1308641123679/2500000000000 : ℝ)^27
        have hw : |(3034634791/5000000000 : ℝ)|=(3034634791/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c309055_s3_s3_8 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ)) (x : Fin 3 → ℝ) :
    (8747603/19531250 : ℝ)*x 0 + (-25408693/5000000000 : ℝ)*x 1 + (44611357/62500000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (8747603/19531250 : ℝ)^35 ≤ (35301953388627/100000000000000 : ℝ)^27 := by
    have hnat : (8747603 : ℕ)^35*100000000000000^27 ≤ 35301953388627^27*19531250^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      8747603 19531250 35301953388627 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (25408693/5000000000 : ℝ)^35 ≤ (53122960883/50000000000000 : ℝ)^27 := by
    have hnat : (25408693 : ℕ)^35*50000000000000^27 ≤ 53122960883^27*5000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      25408693 5000000000 53122960883 50000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (44611357/62500000 : ℝ)^35 ≤ (64591800674233/100000000000000 : ℝ)^27 := by
    have hnat : (44611357 : ℕ)^35*100000000000000^27 ≤ 64591800674233^27*62500000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      44611357 62500000 64591800674233 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (35/8 : ℝ)) 35 27 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(8747603/19531250 : ℝ), (-25408693/5000000000 : ℝ), (44611357/62500000 : ℝ)] ![(35301953388627/100000000000000 : ℝ), (53122960883/50000000000000 : ℝ), (64591800674233/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(8747603/19531250 : ℝ)|^35 ≤ (35301953388627/100000000000000 : ℝ)^27
        have hw : |(8747603/19531250 : ℝ)|=(8747603/19531250 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-25408693/5000000000 : ℝ)|^35 ≤ (53122960883/50000000000000 : ℝ)^27
        have hw : |(-25408693/5000000000 : ℝ)|=(25408693/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(44611357/62500000 : ℝ)|^35 ≤ (64591800674233/100000000000000 : ℝ)^27
        have hw : |(44611357/62500000 : ℝ)|=(44611357/62500000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c309055_s3_s3_9 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ)) (x : Fin 3 → ℝ) :
    (889919381/2000000000 : ℝ)*x 0 + (1367473027/2000000000 : ℝ)*x 1 + (-204922083/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (889919381/2000000000 : ℝ)^35 ≤ (2187758619851/6250000000000 : ℝ)^27 := by
    have hnat : (889919381 : ℕ)^35*6250000000000^27 ≤ 2187758619851^27*2000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      889919381 2000000000 2187758619851 6250000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1367473027/2000000000 : ℝ)^35 ≤ (61089550289637/100000000000000 : ℝ)^27 := by
    have hnat : (1367473027 : ℕ)^35*100000000000000^27 ≤ 61089550289637^27*2000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1367473027 2000000000 61089550289637 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (204922083/2500000000 : ℝ)^35 ≤ (1953155884851/50000000000000 : ℝ)^27 := by
    have hnat : (204922083 : ℕ)^35*50000000000000^27 ≤ 1953155884851^27*2500000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      204922083 2500000000 1953155884851 50000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (35/8 : ℝ)) 35 27 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(889919381/2000000000 : ℝ), (1367473027/2000000000 : ℝ), (-204922083/2500000000 : ℝ)] ![(2187758619851/6250000000000 : ℝ), (61089550289637/100000000000000 : ℝ), (1953155884851/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(889919381/2000000000 : ℝ)|^35 ≤ (2187758619851/6250000000000 : ℝ)^27
        have hw : |(889919381/2000000000 : ℝ)|=(889919381/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1367473027/2000000000 : ℝ)|^35 ≤ (61089550289637/100000000000000 : ℝ)^27
        have hw : |(1367473027/2000000000 : ℝ)|=(1367473027/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-204922083/2500000000 : ℝ)|^35 ≤ (1953155884851/50000000000000 : ℝ)^27
        have hw : |(-204922083/2500000000 : ℝ)|=(204922083/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c309055_s3_s3_13 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ)) (x : Fin 3 → ℝ) :
    (5028741701/10000000000 : ℝ)*x 0 + (6088866459/10000000000 : ℝ)*x 1 + (1201738719/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5028741701/10000000000 : ℝ)^35 ≤ (205103389757/500000000000 : ℝ)^27 := by
    have hnat : (5028741701 : ℕ)^35*500000000000^27 ≤ 205103389757^27*10000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5028741701 10000000000 205103389757 500000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (6088866459/10000000000 : ℝ)^35 ≤ (52564846089107/100000000000000 : ℝ)^27 := by
    have hnat : (6088866459 : ℕ)^35*100000000000000^27 ≤ 52564846089107^27*10000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6088866459 10000000000 52564846089107 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1201738719/10000000000 : ℝ)^35 ≤ (6414475949219/100000000000000 : ℝ)^27 := by
    have hnat : (1201738719 : ℕ)^35*100000000000000^27 ≤ 6414475949219^27*10000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1201738719 10000000000 6414475949219 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (35/8 : ℝ)) 35 27 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5028741701/10000000000 : ℝ), (6088866459/10000000000 : ℝ), (1201738719/10000000000 : ℝ)] ![(205103389757/500000000000 : ℝ), (52564846089107/100000000000000 : ℝ), (6414475949219/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5028741701/10000000000 : ℝ)|^35 ≤ (205103389757/500000000000 : ℝ)^27
        have hw : |(5028741701/10000000000 : ℝ)|=(5028741701/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(6088866459/10000000000 : ℝ)|^35 ≤ (52564846089107/100000000000000 : ℝ)^27
        have hw : |(6088866459/10000000000 : ℝ)|=(6088866459/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1201738719/10000000000 : ℝ)|^35 ≤ (6414475949219/100000000000000 : ℝ)^27
        have hw : |(1201738719/10000000000 : ℝ)|=(1201738719/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c309055_s3_s3_14 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ)) (x : Fin 3 → ℝ) :
    (-25140859/400000000 : ℝ)*x 0 + (5193631357/10000000000 : ℝ)*x 1 + (6257411751/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (25140859/400000000 : ℝ)^35 ≤ (692160533059/25000000000000 : ℝ)^27 := by
    have hnat : (25140859 : ℕ)^35*25000000000000^27 ≤ 692160533059^27*400000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      25140859 400000000 692160533059 25000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5193631357/10000000000 : ℝ)^35 ≤ (42772660732303/100000000000000 : ℝ)^27 := by
    have hnat : (5193631357 : ℕ)^35*100000000000000^27 ≤ 42772660732303^27*10000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5193631357 10000000000 42772660732303 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (6257411751/10000000000 : ℝ)^35 ≤ (54458697124691/100000000000000 : ℝ)^27 := by
    have hnat : (6257411751 : ℕ)^35*100000000000000^27 ≤ 54458697124691^27*10000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6257411751 10000000000 54458697124691 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (35/8 : ℝ)) 35 27 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-25140859/400000000 : ℝ), (5193631357/10000000000 : ℝ), (6257411751/10000000000 : ℝ)] ![(692160533059/25000000000000 : ℝ), (42772660732303/100000000000000 : ℝ), (54458697124691/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-25140859/400000000 : ℝ)|^35 ≤ (692160533059/25000000000000 : ℝ)^27
        have hw : |(-25140859/400000000 : ℝ)|=(25140859/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5193631357/10000000000 : ℝ)|^35 ≤ (42772660732303/100000000000000 : ℝ)^27
        have hw : |(5193631357/10000000000 : ℝ)|=(5193631357/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(6257411751/10000000000 : ℝ)|^35 ≤ (54458697124691/100000000000000 : ℝ)^27
        have hw : |(6257411751/10000000000 : ℝ)|=(6257411751/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c309055_s3_s3_15 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ)) (x : Fin 3 → ℝ) :
    (2084898019/5000000000 : ℝ)*x 0 + (-570354827/10000000000 : ℝ)*x 1 + (720500567/1000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2084898019/5000000000 : ℝ)^35 ≤ (32177791866153/100000000000000 : ℝ)^27 := by
    have hnat : (2084898019 : ℕ)^35*100000000000000^27 ≤ 32177791866153^27*5000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2084898019 5000000000 32177791866153 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (570354827/10000000000 : ℝ)^35 ≤ (2441155967489/100000000000000 : ℝ)^27 := by
    have hnat : (570354827 : ℕ)^35*100000000000000^27 ≤ 2441155967489^27*10000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      570354827 10000000000 2441155967489 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (720500567/1000000000 : ℝ)^35 ≤ (65381052156837/100000000000000 : ℝ)^27 := by
    have hnat : (720500567 : ℕ)^35*100000000000000^27 ≤ 65381052156837^27*1000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      720500567 1000000000 65381052156837 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (35/8 : ℝ)) 35 27 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2084898019/5000000000 : ℝ), (-570354827/10000000000 : ℝ), (720500567/1000000000 : ℝ)] ![(32177791866153/100000000000000 : ℝ), (2441155967489/100000000000000 : ℝ), (65381052156837/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2084898019/5000000000 : ℝ)|^35 ≤ (32177791866153/100000000000000 : ℝ)^27
        have hw : |(2084898019/5000000000 : ℝ)|=(2084898019/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-570354827/10000000000 : ℝ)|^35 ≤ (2441155967489/100000000000000 : ℝ)^27
        have hw : |(-570354827/10000000000 : ℝ)|=(570354827/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(720500567/1000000000 : ℝ)|^35 ≤ (65381052156837/100000000000000 : ℝ)^27
        have hw : |(720500567/1000000000 : ℝ)|=(720500567/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c309055_s3_s3_16 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ)) (x : Fin 3 → ℝ) :
    (310248277/500000000 : ℝ)*x 0 + (5247285131/10000000000 : ℝ)*x 1 + (-315772671/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (310248277/500000000 : ℝ)^35 ≤ (26933873894263/50000000000000 : ℝ)^27 := by
    have hnat : (310248277 : ℕ)^35*50000000000000^27 ≤ 26933873894263^27*500000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      310248277 500000000 26933873894263 50000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5247285131/10000000000 : ℝ)^35 ≤ (21673165451793/50000000000000 : ℝ)^27 := by
    have hnat : (5247285131 : ℕ)^35*50000000000000^27 ≤ 21673165451793^27*10000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5247285131 10000000000 21673165451793 50000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (315772671/5000000000 : ℝ)^35 ≤ (174120081083/6250000000000 : ℝ)^27 := by
    have hnat : (315772671 : ℕ)^35*6250000000000^27 ≤ 174120081083^27*5000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      315772671 5000000000 174120081083 6250000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (35/8 : ℝ)) 35 27 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(310248277/500000000 : ℝ), (5247285131/10000000000 : ℝ), (-315772671/5000000000 : ℝ)] ![(26933873894263/50000000000000 : ℝ), (21673165451793/50000000000000 : ℝ), (174120081083/6250000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(310248277/500000000 : ℝ)|^35 ≤ (26933873894263/50000000000000 : ℝ)^27
        have hw : |(310248277/500000000 : ℝ)|=(310248277/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5247285131/10000000000 : ℝ)|^35 ≤ (21673165451793/50000000000000 : ℝ)^27
        have hw : |(5247285131/10000000000 : ℝ)|=(5247285131/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-315772671/5000000000 : ℝ)|^35 ≤ (174120081083/6250000000000 : ℝ)^27
        have hw : |(-315772671/5000000000 : ℝ)|=(315772671/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c309055_s3_s3_20 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ)) (x : Fin 3 → ℝ) :
    (1561577569/2000000000 : ℝ)*x 0 + (3112291831/10000000000 : ℝ)*x 1 + (42197471/400000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1561577569/2000000000 : ℝ)^35 ≤ (36279531025429/50000000000000 : ℝ)^27 := by
    have hnat : (1561577569 : ℕ)^35*50000000000000^27 ≤ 36279531025429^27*2000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1561577569 2000000000 36279531025429 50000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3112291831/10000000000 : ℝ)^35 ≤ (22023274250493/100000000000000 : ℝ)^27 := by
    have hnat : (3112291831 : ℕ)^35*100000000000000^27 ≤ 22023274250493^27*10000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3112291831 10000000000 22023274250493 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (42197471/400000000 : ℝ)^35 ≤ (541766368423/10000000000000 : ℝ)^27 := by
    have hnat : (42197471 : ℕ)^35*10000000000000^27 ≤ 541766368423^27*400000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      42197471 400000000 541766368423 10000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (35/8 : ℝ)) 35 27 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1561577569/2000000000 : ℝ), (3112291831/10000000000 : ℝ), (42197471/400000000 : ℝ)] ![(36279531025429/50000000000000 : ℝ), (22023274250493/100000000000000 : ℝ), (541766368423/10000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1561577569/2000000000 : ℝ)|^35 ≤ (36279531025429/50000000000000 : ℝ)^27
        have hw : |(1561577569/2000000000 : ℝ)|=(1561577569/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3112291831/10000000000 : ℝ)|^35 ≤ (22023274250493/100000000000000 : ℝ)^27
        have hw : |(3112291831/10000000000 : ℝ)|=(3112291831/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(42197471/400000000 : ℝ)|^35 ≤ (541766368423/10000000000000 : ℝ)^27
        have hw : |(42197471/400000000 : ℝ)|=(42197471/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c309055_s3_s3_21 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ)) (x : Fin 3 → ℝ) :
    (-645717599/10000000000 : ℝ)*x 0 + (2566351/3906250 : ℝ)*x 1 + (4848344613/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (645717599/10000000000 : ℝ)^35 ≤ (716807710773/25000000000000 : ℝ)^27 := by
    have hnat : (645717599 : ℕ)^35*25000000000000^27 ≤ 716807710773^27*10000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      645717599 10000000000 716807710773 25000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2566351/3906250 : ℝ)^35 ≤ (58009422813489/100000000000000 : ℝ)^27 := by
    have hnat : (2566351 : ℕ)^35*100000000000000^27 ≤ 58009422813489^27*3906250^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2566351 3906250 58009422813489 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4848344613/10000000000 : ℝ)^35 ≤ (39123346337079/100000000000000 : ℝ)^27 := by
    have hnat : (4848344613 : ℕ)^35*100000000000000^27 ≤ 39123346337079^27*10000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4848344613 10000000000 39123346337079 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (35/8 : ℝ)) 35 27 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-645717599/10000000000 : ℝ), (2566351/3906250 : ℝ), (4848344613/10000000000 : ℝ)] ![(716807710773/25000000000000 : ℝ), (58009422813489/100000000000000 : ℝ), (39123346337079/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-645717599/10000000000 : ℝ)|^35 ≤ (716807710773/25000000000000 : ℝ)^27
        have hw : |(-645717599/10000000000 : ℝ)|=(645717599/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2566351/3906250 : ℝ)|^35 ≤ (58009422813489/100000000000000 : ℝ)^27
        have hw : |(2566351/3906250 : ℝ)|=(2566351/3906250 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4848344613/10000000000 : ℝ)|^35 ≤ (39123346337079/100000000000000 : ℝ)^27
        have hw : |(4848344613/10000000000 : ℝ)|=(4848344613/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c309055_s3_s3_22 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ)) (x : Fin 3 → ℝ) :
    (3108472289/5000000000 : ℝ)*x 0 + (-3147829/500000000 : ℝ)*x 1 + (2740121197/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (3108472289/5000000000 : ℝ)^35 ≤ (1687581072741/3125000000000 : ℝ)^27 := by
    have hnat : (3108472289 : ℕ)^35*3125000000000^27 ≤ 1687581072741^27*5000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3108472289 5000000000 1687581072741 3125000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3147829/500000000 : ℝ)^35 ≤ (1753134267/1250000000000 : ℝ)^27 := by
    have hnat : (3147829 : ℕ)^35*1250000000000^27 ≤ 1753134267^27*500000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3147829 500000000 1753134267 1250000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2740121197/5000000000 : ℝ)^35 ≤ (11464288730281/25000000000000 : ℝ)^27 := by
    have hnat : (2740121197 : ℕ)^35*25000000000000^27 ≤ 11464288730281^27*5000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2740121197 5000000000 11464288730281 25000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (35/8 : ℝ)) 35 27 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(3108472289/5000000000 : ℝ), (-3147829/500000000 : ℝ), (2740121197/5000000000 : ℝ)] ![(1687581072741/3125000000000 : ℝ), (1753134267/1250000000000 : ℝ), (11464288730281/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(3108472289/5000000000 : ℝ)|^35 ≤ (1687581072741/3125000000000 : ℝ)^27
        have hw : |(3108472289/5000000000 : ℝ)|=(3108472289/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-3147829/500000000 : ℝ)|^35 ≤ (1753134267/1250000000000 : ℝ)^27
        have hw : |(-3147829/500000000 : ℝ)|=(3147829/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2740121197/5000000000 : ℝ)|^35 ≤ (11464288730281/25000000000000 : ℝ)^27
        have hw : |(2740121197/5000000000 : ℝ)|=(2740121197/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c309055_s3_s3_23 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ)) (x : Fin 3 → ℝ) :
    (4215460317/10000000000 : ℝ)*x 0 + (26661037/39062500 : ℝ)*x 1 + (-1201913717/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4215460317/10000000000 : ℝ)^35 ≤ (8158831774219/25000000000000 : ℝ)^27 := by
    have hnat : (4215460317 : ℕ)^35*25000000000000^27 ≤ 8158831774219^27*10000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4215460317 10000000000 8158831774219 25000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (26661037/39062500 : ℝ)^35 ≤ (60948986075621/100000000000000 : ℝ)^27 := by
    have hnat : (26661037 : ℕ)^35*100000000000000^27 ≤ 60948986075621^27*39062500^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      26661037 39062500 60948986075621 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1201913717/10000000000 : ℝ)^35 ≤ (1603921705043/25000000000000 : ℝ)^27 := by
    have hnat : (1201913717 : ℕ)^35*25000000000000^27 ≤ 1603921705043^27*10000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1201913717 10000000000 1603921705043 25000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (35/8 : ℝ)) 35 27 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4215460317/10000000000 : ℝ), (26661037/39062500 : ℝ), (-1201913717/10000000000 : ℝ)] ![(8158831774219/25000000000000 : ℝ), (60948986075621/100000000000000 : ℝ), (1603921705043/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4215460317/10000000000 : ℝ)|^35 ≤ (8158831774219/25000000000000 : ℝ)^27
        have hw : |(4215460317/10000000000 : ℝ)|=(4215460317/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(26661037/39062500 : ℝ)|^35 ≤ (60948986075621/100000000000000 : ℝ)^27
        have hw : |(26661037/39062500 : ℝ)|=(26661037/39062500 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1201913717/10000000000 : ℝ)|^35 ≤ (1603921705043/25000000000000 : ℝ)^27
        have hw : |(-1201913717/10000000000 : ℝ)|=(1201913717/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c309055_s3_s3_27 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ)) (x : Fin 3 → ℝ) :
    (1528873481/2000000000 : ℝ)*x 0 + (488877741/2000000000 : ℝ)*x 1 + (1054736201/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1528873481/2000000000 : ℝ)^35 ≤ (17648837103043/25000000000000 : ℝ)^27 := by
    have hnat : (1528873481 : ℕ)^35*25000000000000^27 ≤ 17648837103043^27*2000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1528873481 2000000000 17648837103043 25000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (488877741/2000000000 : ℝ)^35 ≤ (16102280390957/100000000000000 : ℝ)^27 := by
    have hnat : (488877741 : ℕ)^35*100000000000000^27 ≤ 16102280390957^27*2000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      488877741 2000000000 16102280390957 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1054736201/5000000000 : ℝ)^35 ≤ (1330237118653/10000000000000 : ℝ)^27 := by
    have hnat : (1054736201 : ℕ)^35*10000000000000^27 ≤ 1330237118653^27*5000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1054736201 5000000000 1330237118653 10000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (35/8 : ℝ)) 35 27 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1528873481/2000000000 : ℝ), (488877741/2000000000 : ℝ), (1054736201/5000000000 : ℝ)] ![(17648837103043/25000000000000 : ℝ), (16102280390957/100000000000000 : ℝ), (1330237118653/10000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1528873481/2000000000 : ℝ)|^35 ≤ (17648837103043/25000000000000 : ℝ)^27
        have hw : |(1528873481/2000000000 : ℝ)|=(1528873481/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(488877741/2000000000 : ℝ)|^35 ≤ (16102280390957/100000000000000 : ℝ)^27
        have hw : |(488877741/2000000000 : ℝ)|=(488877741/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1054736201/5000000000 : ℝ)|^35 ≤ (1330237118653/10000000000000 : ℝ)^27
        have hw : |(1054736201/5000000000 : ℝ)|=(1054736201/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_c309055_s3 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (159247/100000 : ℝ) (91323/50000 : ℝ) (77509/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, true]])
    (hprev2 : (0 : ℝ) ≤ ((6869/10000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(6869/10000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(67259/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(67259/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(34371/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(34371/50000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((51173/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(51173/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(51859/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(51859/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(3297/6250 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(3297/6250 : ℝ)*X 1 2) := by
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
  have base19 : ((1 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    linarith only [(f.coord 1 2).2]
  have base21 : ((1 : ℝ)*X 2 0+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    linarith only [(f.coord 2 0).2]
  have base23 : ((1 : ℝ)*X 2 1+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    linarith only [(f.coord 2 1).2]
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
  rcases hprev2 with ⟨ratio_s2_0,ratio_s2_1,ratio_s2_2⟩
  have s3_pow0 : (6869/10000 : ℝ) ^ (69/16 : ℝ) ≤ (19797178066278822283/100000000000000000000 : ℝ) := by
    have hpowers : (6869/10000 : ℝ)^69 ≤ (19797178066278822283/100000000000000000000 : ℝ)^16 := by
      have hnat : (6869 : ℕ)^69*100000000000000000000^16 ≤ 19797178066278822283^16*10000^69 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        6869 10000 19797178066278822283 100000000000000000000 69 16 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (6869/10000 : ℝ)) (X := (19797178066278822283/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 69 16 (by norm_num) hpowers
    exact h
  have s3_corner0a : (119797178066278822283/100000000000000000000 : ℝ) ≤ (10427747659410509/10000000000000000 : ℝ) ^ (69/16 : ℝ) := by
    have hpowers : (119797178066278822283/100000000000000000000 : ℝ)^16 ≤ (10427747659410509/10000000000000000 : ℝ)^69 := by
      have hnat : (119797178066278822283 : ℕ)^16*10000000000000000^69 ≤ 10427747659410509^69*100000000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        119797178066278822283 100000000000000000000 10427747659410509 10000000000000000 16 69 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10427747659410509/10000000000000000 : ℝ)) (X := (119797178066278822283/100000000000000000000 : ℝ)) (by norm_num) 69 16 (by norm_num) hpowers
    exact h
  have s3_corner0b : (69797178066278822283/50000000000000000000 : ℝ) ≤ (2701049578764737/2500000000000000 : ℝ) ^ (69/16 : ℝ) := by
    have hpowers : (69797178066278822283/50000000000000000000 : ℝ)^16 ≤ (2701049578764737/2500000000000000 : ℝ)^69 := by
      have hnat : (69797178066278822283 : ℕ)^16*2500000000000000^69 ≤ 2701049578764737^69*50000000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        69797178066278822283 50000000000000000000 2701049578764737 2500000000000000 16 69 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2701049578764737/2500000000000000 : ℝ)) (X := (69797178066278822283/50000000000000000000 : ℝ)) (by norm_num) 69 16 (by norm_num) hpowers
    exact h
  have major_s3_0 : P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0))+(427747659410509/6869000000000000 : ℝ)*((1 : ℝ)*(X 1 1+X 2 1))+(376450655648439/6869000000000000 : ℝ)*((1 : ℝ)*(X 1 2+X 2 2)) := by
    have hh := chart_majorant (a := (69/16 : ℝ)) (rho := (6869/10000 : ℝ)) (alpha := (427747659410509/6869000000000000 : ℝ)) (beta := (376450655648439/6869000000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s3_pow0,s3_corner0a]) (by linarith only [s3_pow0,s3_corner0b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, true]] hX 0 (by
        change ((1 : ℝ)*pair X 0 1) ≤ (6869/10000 : ℝ)*((1 : ℝ)*pair X 0 0)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s2_0])
    change lpNorm p (pair X 0) ≤ ((1 : ℝ)*pair X 0 0)+(427747659410509/6869000000000000 : ℝ)*((1 : ℝ)*pair X 0 1)+(376450655648439/6869000000000000 : ℝ)*((1 : ℝ)*pair X 0 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s3_pow1 : (67259/100000 : ℝ) ^ (69/16 : ℝ) ≤ (18078967572612962323/100000000000000000000 : ℝ) := by
    have hpowers : (67259/100000 : ℝ)^69 ≤ (18078967572612962323/100000000000000000000 : ℝ)^16 := by
      have hnat : (67259 : ℕ)^69*100000000000000000000^16 ≤ 18078967572612962323^16*100000^69 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        67259 100000 18078967572612962323 100000000000000000000 69 16 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (67259/100000 : ℝ)) (X := (18078967572612962323/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 69 16 (by norm_num) hpowers
    exact h
  have s3_corner1a : (118078967572612962323/100000000000000000000 : ℝ) ≤ (10392874025351667/10000000000000000 : ℝ) ^ (69/16 : ℝ) := by
    have hpowers : (118078967572612962323/100000000000000000000 : ℝ)^16 ≤ (10392874025351667/10000000000000000 : ℝ)^69 := by
      have hnat : (118078967572612962323 : ℕ)^16*10000000000000000^69 ≤ 10392874025351667^69*100000000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        118078967572612962323 100000000000000000000 10392874025351667 10000000000000000 16 69 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10392874025351667/10000000000000000 : ℝ)) (X := (118078967572612962323/100000000000000000000 : ℝ)) (by norm_num) 69 16 (by norm_num) hpowers
    exact h
  have s3_corner1b : (68078967572612962323/50000000000000000000 : ℝ) ≤ (10741932640890697/10000000000000000 : ℝ) ^ (69/16 : ℝ) := by
    have hpowers : (68078967572612962323/50000000000000000000 : ℝ)^16 ≤ (10741932640890697/10000000000000000 : ℝ)^69 := by
      have hnat : (68078967572612962323 : ℕ)^16*10000000000000000^69 ≤ 10741932640890697^69*50000000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        68078967572612962323 50000000000000000000 10741932640890697 10000000000000000 16 69 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10741932640890697/10000000000000000 : ℝ)) (X := (68078967572612962323/50000000000000000000 : ℝ)) (by norm_num) 69 16 (by norm_num) hpowers
    exact h
  have major_s3_1 : P 1 ≤ ((1 : ℝ)*(X 0 1+X 2 1))+(392874025351667/6725900000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 2 0))+(34905861553903/672590000000000 : ℝ)*((-1 : ℝ)*(X 0 2+X 2 2)) := by
    have hh := chart_majorant (a := (69/16 : ℝ)) (rho := (67259/100000 : ℝ)) (alpha := (392874025351667/6725900000000000 : ℝ)) (beta := (34905861553903/672590000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s3_pow1,s3_corner1a]) (by linarith only [s3_pow1,s3_corner1b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, true]] hX 1 (by
        change ((1 : ℝ)*pair X 1 0) ≤ (67259/100000 : ℝ)*((1 : ℝ)*pair X 1 1)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s2_1])
    change lpNorm p (pair X 1) ≤ ((1 : ℝ)*pair X 1 1)+(392874025351667/6725900000000000 : ℝ)*((1 : ℝ)*pair X 1 0)+(34905861553903/672590000000000 : ℝ)*((-1 : ℝ)*pair X 1 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s3_pow2 : (34371/50000 : ℝ) ^ (69/16 : ℝ) ≤ (1986189035034534471/10000000000000000000 : ℝ) := by
    have hpowers : (34371/50000 : ℝ)^69 ≤ (1986189035034534471/10000000000000000000 : ℝ)^16 := by
      have hnat : (34371 : ℕ)^69*10000000000000000000^16 ≤ 1986189035034534471^16*50000^69 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        34371 50000 1986189035034534471 10000000000000000000 69 16 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (34371/50000 : ℝ)) (X := (1986189035034534471/10000000000000000000 : ℝ)) (by norm_num) (by norm_num) 69 16 (by norm_num) hpowers
    exact h
  have s3_corner2a : (11986189035034534471/10000000000000000000 : ℝ) ≤ (1303631695506703/1250000000000000 : ℝ) ^ (69/16 : ℝ) := by
    have hpowers : (11986189035034534471/10000000000000000000 : ℝ)^16 ≤ (1303631695506703/1250000000000000 : ℝ)^69 := by
      have hnat : (11986189035034534471 : ℕ)^16*1250000000000000^69 ≤ 1303631695506703^69*10000000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        11986189035034534471 10000000000000000000 1303631695506703 1250000000000000 16 69 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (1303631695506703/1250000000000000 : ℝ)) (X := (11986189035034534471/10000000000000000000 : ℝ)) (by norm_num) 69 16 (by norm_num) hpowers
    exact h
  have s3_corner2b : (6986189035034534471/5000000000000000000 : ℝ) ≤ (5403260145506031/5000000000000000 : ℝ) ^ (69/16 : ℝ) := by
    have hpowers : (6986189035034534471/5000000000000000000 : ℝ)^16 ≤ (5403260145506031/5000000000000000 : ℝ)^69 := by
      have hnat : (6986189035034534471 : ℕ)^16*5000000000000000^69 ≤ 5403260145506031^69*5000000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        6986189035034534471 5000000000000000000 5403260145506031 5000000000000000 16 69 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5403260145506031/5000000000000000 : ℝ)) (X := (6986189035034534471/5000000000000000000 : ℝ)) (by norm_num) 69 16 (by norm_num) hpowers
    exact h
  have major_s3_2 : P 2 ≤ ((1 : ℝ)*(X 0 2+X 1 2))+(53631695506703/859275000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 1 0))+(188733363479219/3437100000000000 : ℝ)*((1 : ℝ)*(X 0 1+X 1 1)) := by
    have hh := chart_majorant (a := (69/16 : ℝ)) (rho := (34371/50000 : ℝ)) (alpha := (53631695506703/859275000000000 : ℝ)) (beta := (188733363479219/3437100000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s3_pow2,s3_corner2a]) (by linarith only [s3_pow2,s3_corner2b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, true]] hX 2 (by
        change ((1 : ℝ)*pair X 2 0) ≤ (34371/50000 : ℝ)*((1 : ℝ)*pair X 2 2)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s2_2])
    change lpNorm p (pair X 2) ≤ ((1 : ℝ)*pair X 2 2)+(53631695506703/859275000000000 : ℝ)*((1 : ℝ)*pair X 2 0)+(188733363479219/3437100000000000 : ℝ)*((1 : ℝ)*pair X 2 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have sp_s3_0 : ((-76364829/400000000 : ℝ)*X 0 0+(5776078569/10000000000 : ℝ)*X 0 1+(4857617091/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c309055_s3_s3_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s3_6 : ((6171206439/10000000000 : ℝ)*X 0 0+(157982037/400000000 : ℝ)*X 0 1+(623284791/2500000000 : ℝ)*X 0 2+(6171206439/10000000000 : ℝ)*X 1 0+(157982037/400000000 : ℝ)*X 1 1+(623284791/2500000000 : ℝ)*X 1 2+(6171206439/10000000000 : ℝ)*X 2 0+(157982037/400000000 : ℝ)*X 2 1+(623284791/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c309055_s3_s3_6 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s3_7 : ((-1420910973/10000000000 : ℝ)*X 0 0+(4901858923/10000000000 : ℝ)*X 0 1+(3034634791/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c309055_s3_s3_7 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s3_8 : ((8747603/19531250 : ℝ)*X 1 0+(-25408693/5000000000 : ℝ)*X 1 1+(44611357/62500000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c309055_s3_s3_8 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s3_9 : ((889919381/2000000000 : ℝ)*X 2 0+(1367473027/2000000000 : ℝ)*X 2 1+(-204922083/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c309055_s3_s3_9 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s3_13 : ((5028741701/10000000000 : ℝ)*X 0 0+(6088866459/10000000000 : ℝ)*X 0 1+(1201738719/10000000000 : ℝ)*X 0 2+(5028741701/10000000000 : ℝ)*X 1 0+(6088866459/10000000000 : ℝ)*X 1 1+(1201738719/10000000000 : ℝ)*X 1 2+(5028741701/10000000000 : ℝ)*X 2 0+(6088866459/10000000000 : ℝ)*X 2 1+(1201738719/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c309055_s3_s3_13 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s3_14 : ((-25140859/400000000 : ℝ)*X 0 0+(5193631357/10000000000 : ℝ)*X 0 1+(6257411751/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c309055_s3_s3_14 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s3_15 : ((2084898019/5000000000 : ℝ)*X 1 0+(-570354827/10000000000 : ℝ)*X 1 1+(720500567/1000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c309055_s3_s3_15 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s3_16 : ((310248277/500000000 : ℝ)*X 2 0+(5247285131/10000000000 : ℝ)*X 2 1+(-315772671/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c309055_s3_s3_16 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s3_20 : ((1561577569/2000000000 : ℝ)*X 0 0+(3112291831/10000000000 : ℝ)*X 0 1+(42197471/400000000 : ℝ)*X 0 2+(1561577569/2000000000 : ℝ)*X 1 0+(3112291831/10000000000 : ℝ)*X 1 1+(42197471/400000000 : ℝ)*X 1 2+(1561577569/2000000000 : ℝ)*X 2 0+(3112291831/10000000000 : ℝ)*X 2 1+(42197471/400000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c309055_s3_s3_20 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s3_21 : ((-645717599/10000000000 : ℝ)*X 0 0+(2566351/3906250 : ℝ)*X 0 1+(4848344613/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c309055_s3_s3_21 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s3_22 : ((3108472289/5000000000 : ℝ)*X 1 0+(-3147829/500000000 : ℝ)*X 1 1+(2740121197/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c309055_s3_s3_22 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s3_23 : ((4215460317/10000000000 : ℝ)*X 2 0+(26661037/39062500 : ℝ)*X 2 1+(-1201913717/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c309055_s3_s3_23 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s3_27 : ((1528873481/2000000000 : ℝ)*X 0 0+(488877741/2000000000 : ℝ)*X 0 1+(1054736201/5000000000 : ℝ)*X 0 2+(1528873481/2000000000 : ℝ)*X 1 0+(488877741/2000000000 : ℝ)*X 1 1+(1054736201/5000000000 : ℝ)*X 1 2+(1528873481/2000000000 : ℝ)*X 2 0+(488877741/2000000000 : ℝ)*X 2 1+(1054736201/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c309055_s3_s3_27 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have ratio_s3_0 : (0 : ℝ) ≤ ((51173/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(51173/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (5863853817082338468618827662319/330822357965437500000000000000000000 : ℝ) := by norm_num
    linear_combination (9460561/1000000000000 : ℝ)*(base19) + (77285833557/500000000000 : ℝ)*(base49) + (3873014349041/1000000000000 : ℝ)*(major_s3_0) + (3873014349041/1000000000000 : ℝ)*(major_s3_1) + (3873014349041/1000000000000 : ℝ)*(major_s3_2) + (4880301/100000000000 : ℝ)*(sp_s3_0) + (1869393/200000000000 : ℝ)*(sp_s3_6) + (66423603081/12500000000 : ℝ)*(sp_s3_7) + (5313852495879/1000000000000 : ℝ)*(sp_s3_8) + (664209127457/125000000000 : ℝ)*(sp_s3_9) + (152004412339/62500000000 : ℝ)*(sp_s3_13) + (80888889/1000000000000 : ℝ)*(sp_s3_15) + (2897919/500000000000 : ℝ)*(sp_s3_21) + (269825673/1000000000000 : ℝ)*(sp_s3_23) + (2432079944389/1000000000000 : ℝ)*(f.failure) + (5313942845329/1000000000000 : ℝ)*(f.sum) + (7111291363507729973/46235181780000000000000000000000 : ℝ)*base62 + (1097334038097769/3437100000000000000000000000 : ℝ)*base65 + (36602937615257/672590000000000000000000000 : ℝ)*base67 + (216208076301529/1718550000000000000000000000 : ℝ)*base68 + (13707433273268208691/236094399000000000000000000000000 : ℝ)*base70 + (2380687209842401/6869000000000000000000000000 : ℝ)*base72 + (1470073817797853/6725900000000000000000000000 : ℝ)*base74 + (1987623561441431/6869000000000000000000000000 : ℝ)*base76 + (101143396957778502259/462002071000000000000000000000000 : ℝ)*base78 + (1/1000000000000 : ℝ)*base80 + (15083/100000000000000000 : ℝ)*base87 + (15083/100000000000000000 : ℝ)*base89 + (15083/100000000000000000 : ℝ)*base91 + hcertificate_margin
  have ratio_s3_1 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(51859/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(51859/100000 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (98533171176385356997/22914000000000000000000000 : ℝ) := by norm_num
    linear_combination (102271/500000000000 : ℝ)*(base21) + (615611/500000000000 : ℝ)*(base39) + (41152387667/500000000000 : ℝ)*(base49) + (63019/500000000000 : ℝ)*(base60) + (706122394177/200000000000 : ℝ)*(major_s3_0) + (706122394177/200000000000 : ℝ)*(major_s3_1) + (706122394177/200000000000 : ℝ)*(major_s3_2) + (2357799/250000000000 : ℝ)*(sp_s3_7) + (28628681/1000000000000 : ℝ)*(sp_s3_8) + (4844146525933/1000000000000 : ℝ)*(sp_s3_14) + (75689489507/15625000000 : ℝ)*(sp_s3_15) + (2422077876293/500000000000 : ℝ)*(sp_s3_16) + (277130411309/125000000000 : ℝ)*(sp_s3_20) + (5815197/250000000000 : ℝ)*(sp_s3_27) + (110853327563/50000000000 : ℝ)*(f.failure) + (605519494641/125000000000 : ℝ)*(f.sum) + (12912272057137613861/46235181780000000000000000000000 : ℝ)*base62 + (97159880396899/687420000000000000000000000 : ℝ)*base64 + (46883039329471/168147500000000000000000000 : ℝ)*base66 + (155364793071379/171855000000000000000000000 : ℝ)*base68 + (22222173187251131173/47218879800000000000000000000000 : ℝ)*base71 + (595137916525577/1373800000000000000000000000 : ℝ)*base72 + (171046523893499/1345180000000000000000000000 : ℝ)*base75 + (207339077864347/1373800000000000000000000000 : ℝ)*base76 + (59777589020835357297/92400414200000000000000000000000 : ℝ)*base79 + (1/1000000000000 : ℝ)*base81 + (1/1000000000000 : ℝ)*base83 + (61/5000000000000000 : ℝ)*base87 + (61/5000000000000000 : ℝ)*base89 + (61/5000000000000000 : ℝ)*base91 + hcertificate_margin
  have ratio_s3_2 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(3297/6250 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(3297/6250 : ℝ)*X 1 2) := by
    have hcertificate_margin : (0 : ℝ) ≤ (571380189642680582564739583/39349066500000000000000000000000 : ℝ) := by norm_num
    linear_combination (473427/250000000000 : ℝ)*(base23) + (102277884049/1000000000000 : ℝ)*(base40) + (3545004913/125000000000 : ℝ)*(base49) + (1345379/500000000000 : ℝ)*(base59) + (3695363878343/1000000000000 : ℝ)*(major_s3_0) + (3695363878343/1000000000000 : ℝ)*(major_s3_1) + (3695363878343/1000000000000 : ℝ)*(major_s3_2) + (3180879/125000000000 : ℝ)*(sp_s3_0) + (2476051/62500000000 : ℝ)*(sp_s3_9) + (59095579/500000000000 : ℝ)*(sp_s3_20) + (2535087041113/500000000000 : ℝ)*(sp_s3_21) + (5070199529257/1000000000000 : ℝ)*(sp_s3_22) + (5070158018733/1000000000000 : ℝ)*(sp_s3_23) + (2320405195997/1000000000000 : ℝ)*(sp_s3_27) + (464104677431/200000000000 : ℝ)*(f.failure) + (5070199529257/1000000000000 : ℝ)*(f.sum) + (17574722973281064541/46235181780000000000000000000000 : ℝ)*base63 + (2863082702264093/3437100000000000000000000000 : ℝ)*base64 + (9371847753539/26903600000000000000000000 : ℝ)*base66 + (60668269686203/1718550000000000000000000000 : ℝ)*base69 + (73763820326655590807/236094399000000000000000000000000 : ℝ)*base71 + (3564196654867223/6869000000000000000000000000 : ℝ)*base72 + (265161469974459/6725900000000000000000000000 : ℝ)*base74 + (750835897685487/6869000000000000000000000000 : ℝ)*base77 + (58916762416365488243/462002071000000000000000000000000 : ℝ)*base79 + (1/1000000000000 : ℝ)*base81 + (5543/20000000000000000 : ℝ)*base86 + (5543/20000000000000000 : ℝ)*base88 + (5543/20000000000000000 : ℝ)*base90 + hcertificate_margin
  exact ⟨ratio_s3_0,ratio_s3_1,ratio_s3_2⟩

end HlawkaSchatten.DiagonalCutoff4

theorem solution (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (159247/100000 : ℝ) (91323/50000 : ℝ) (77509/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, true]])
    (hprev2 : (0 : ℝ) ≤ ((6869/10000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(6869/10000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(67259/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(67259/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(34371/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(34371/50000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((51173/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(51173/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(51859/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(51859/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(3297/6250 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(3297/6250 : ℝ)*X 1 2) := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c309055_s3 p hpa hpb X hX hprev2

#print axioms solution
