-- Prove2me | solution 1 for Hlawka320.strongSlice2g62
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T15:28:11.154748+00:00
-- url     : https://prove2.me/submissions/d6627f5b-6bd4-4421-964c-db2e99d2d791

import Definitions.hex_67.hex_a4.Def_HlawkaSchatten_DiagonalConstruction_BoxHessian
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_a5.hex_4e.Def_HlawkaSchatten_DiagonalConstruction_Coordinates
import Definitions.hex_db.hex_77.Def_HlawkaSchatten_DiagonalConstruction_Normalization
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Normed.Module.Convex
import Definitions.hex_0b.hex_49.Def_HlawkaSchatten_DiagonalConstruction_ScalarBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_40.hex_83.Def_HlawkaSchatten_DiagonalConstruction_Localization
import Definitions.hex_da.hex_a2.Def_HlawkaSchatten_DiagonalConstruction_NormHessian
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Definitions.hex_ee.hex_94.Def_HlawkaSchatten_DiagonalConstruction_BoxGeometry
import Definitions.hex_da.hex_95.Def_HlawkaSchatten_DiagonalConstruction_BoxCoordinates
import Mathlib.Tactic.GCongr
import Definitions.hex_14.hex_9c.Def_HlawkaSchatten_DiagonalConstruction_BoxConvexity
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

set_option Elab.async false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxRecDepth 14000
set_option maxHeartbeats 30000000

section

open scoped BigOperators

namespace HlawkaSchatten.MatrixCertificate

noncomputable def quadratic {n : ℕ} (H : Fin n → Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, H i j * x i * x j

def scaledSchur {n : ℕ} (A : Fin (n+1) → Fin (n+1) → ℤ) (i j : Fin n) : ℤ :=
  A 0 0 * A i.succ j.succ - A 0 i.succ * A 0 j.succ

def check : (n : ℕ) → (Fin n → Fin n → ℤ) → Bool
  | 0, _ => true
  | n+1, A => decide (0 < A 0 0) && check n (scaledSchur A)

private theorem completeSquare {n : ℕ} (H : Fin (n+1) → Fin (n+1) → ℝ)
    (hH : ∀ i j, H i j = H j i) (x : Fin (n+1) → ℝ) :
    H 0 0 * quadratic H x =
      (H 0 0 * x 0 + ∑ i : Fin n, H 0 i.succ * x i.succ)^2 +
      quadratic (fun i j : Fin n => H 0 0 * H i.succ j.succ - H 0 i.succ * H 0 j.succ)
        (fun i : Fin n => x i.succ) := by
  let C := ∑ i : Fin n, H 0 i.succ*x i.succ
  let D := ∑ i : Fin n, ∑ j : Fin n, H i.succ j.succ*x i.succ*x j.succ
  have hr : (∑ j : Fin n, H 0 j.succ*x 0*x j.succ) = x 0*C := by
    simp only [C, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hc : (∑ i : Fin n, H i.succ 0*x i.succ*x 0) = x 0*C := by
    simp only [C, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hH i.succ 0]
    ring
  have hsplit : quadratic H x = H 0 0*x 0*x 0+x 0*C+x 0*C+D := by
    unfold quadratic
    rw [Fin.sum_univ_succ]
    simp_rw [Fin.sum_univ_succ,Finset.sum_add_distrib]
    rw [hr,hc]
    simp [D,add_assoc]
  have hd' : (∑ i : Fin n, ∑ j : Fin n, H 0 0*H i.succ j.succ*x i.succ*x j.succ) = H 0 0*D := by
    simp only [D,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hc' : (∑ i : Fin n, ∑ j : Fin n, H 0 i.succ*H 0 j.succ*x i.succ*x j.succ) = C*C := by
    simp only [C,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hS : quadratic (fun i j : Fin n => H 0 0*H i.succ j.succ-H 0 i.succ*H 0 j.succ)
      (fun i : Fin n => x i.succ) = H 0 0*D-C*C := by
    simp only [quadratic,sub_mul,Finset.sum_sub_distrib,hd',hc']
  rw [hsplit,hS]
  change H 0 0*(H 0 0*x 0*x 0+x 0*C+x 0*C+D) = (H 0 0*x 0+C)^2+(H 0 0*D-C*C)
  ring

theorem sound (n : ℕ) (A : Fin n → Fin n → ℤ) (hA : ∀ i j, A i j = A j i)
    (hcheck : check n A = true) (x : Fin n → ℝ) :
    0 ≤ quadratic (fun i j => (A i j : ℝ)) x := by
  induction n with
  | zero => simp [quadratic]
  | succ n ih =>
      have recorded : (decide (0 < A 0 0) && check n (scaledSchur A)) = true := hcheck
      have h := Bool.and_eq_true_iff.mp recorded
      have ha : (0:ℝ) < (A 0 0 : ℝ) := by exact_mod_cast of_decide_eq_true h.1
      have hS (i j : Fin n) : scaledSchur A i j = scaledSchur A j i := by
        unfold scaledSchur
        rw [hA i.succ j.succ,mul_comm (A 0 i.succ) (A 0 j.succ)]
      have hq := ih (scaledSchur A) hS h.2 (fun i : Fin n => x i.succ)
      simpa only [scaledSchur,Int.cast_sub,Int.cast_mul] using (show 0 ≤ quadratic _ x from by
        refine nonneg_of_mul_nonneg_left ?_ ha
        rw [mul_comm,completeSquare (fun i j => (A i j : ℝ)) (fun i j => by rw [hA i j]) x]
        exact add_nonneg (sq_nonneg _) (by simpa only [scaledSchur,Int.cast_sub,Int.cast_mul] using hq))


end HlawkaSchatten.MatrixCertificate
end

section

/- Portions adapted from the accepted Prove2Me proofs e2a20870, 936285f6, 5be64096 and 80c17568 (Apache-2.0). -/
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
namespace HlawkaSchatten.DiagonalCutoff12
theorem norm_cap_of_power_budget {p a U : ℝ} (hp : 0 < p) (ha : 0 ≤ a)
    (hap : a ≤ p) (hU : 0 ≤ U) (b x : Fin 3 → ℝ)
    (hb0 : ∀ i, 0 ≤ b i) (hb1 : ∀ i, b i ≤ 1)
    (hx : ∀ i, |x i| ≤ U*b i) (hbudget : (∑ i, (b i)^a) ≤ 1) :
    lpNorm p x ≤ U := by
  have hs : (∑ i, (b i)^p) ≤ 1 :=
    (Finset.sum_le_sum fun i _ => Real.rpow_le_rpow_of_exponent_ge'
      (hb0 i) (hb1 i) ha hap).trans hbudget
  have hsum : (∑ i, ‖x i‖^p) ≤ U^p := by
    calc
      _ ≤ ∑ i, U^p*(b i)^p := by
        apply Finset.sum_le_sum
        intro i _
        rw [Real.norm_eq_abs, ← Real.mul_rpow hU (hb0 i)]
        exact Real.rpow_le_rpow (abs_nonneg _) (hx i) hp.le
      _ = U^p*(∑ i, (b i)^p) := by rw [Finset.mul_sum]
      _ ≤ U^p*1 := mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg hU p)
      _ = U^p := mul_one _
  have h := Real.rpow_le_rpow
    (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg (x i)) p)
    hsum (one_div_nonneg.mpr hp.le)
  rw [one_div, Real.rpow_rpow_inv hU hp.ne'] at h
  simpa only [lpNorm, one_div] using h
end HlawkaSchatten.DiagonalCutoff12
namespace HlawkaSchatten.DiagonalCutoff6
theorem norm_cap_power_sum {p a C : ℝ} (hp : 0 < p) (ha : 0 ≤ a)
    (hap : a ≤ p) (hC : 0 < C) (x : Fin 3 → ℝ)
    (hx : ∀ i, |x i| ≤ C) (hbudget : (∑ i, |x i|^a) ≤ C^a) :
    lpNorm p x ≤ C := by
  apply HlawkaSchatten.DiagonalCutoff12.norm_cap_of_power_budget hp ha hap hC.le
    (fun i => |x i|/C) x
  · intro i; positivity
  · intro i; exact (div_le_one hC).mpr (hx i)
  · intro i; rw [mul_div_cancel₀ _ hC.ne']
  · simp_rw [Real.div_rpow (abs_nonneg _) hC.le]
    rw [← Finset.sum_div]
    exact (div_le_one (Real.rpow_pos_of_pos hC a)).mpr hbudget
end HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalConstruction
theorem cyclicA_pos {p t : ℝ} (ht : 0 ≤ t) : 0 < cyclicA p t := by
  unfold cyclicA
  exact Real.rpow_pos_of_pos (by positivity) _

/-- The cyclic pair-sum norm is nonneg. -/
theorem cyclicB_nonneg (p t : ℝ) : 0 ≤ cyclicB p t := by
  unfold cyclicB
  positivity

/-- Raising `cyclicA` to the `p`-th power recovers `t^p + 2`. -/
theorem cyclicA_rpow {p t : ℝ} (hp : 0 < p) (ht : 0 ≤ t) :
    cyclicA p t ^ p = t ^ p + 2 := by
  rw [cyclicA, ← Real.rpow_mul (by positivity : 0 ≤ t ^ p + 2),
    one_div_mul_cancel hp.ne', Real.rpow_one]

/-- Raising `cyclicB` to the `p`-th power recovers `2|1-t|^p + 2^p`. -/
theorem cyclicB_rpow {p : ℝ} (hp : 0 < p) (t : ℝ) :
    cyclicB p t ^ p = 2 * |1 - t| ^ p + (2 : ℝ) ^ p := by
  rw [cyclicB, ← Real.rpow_mul (by positivity :
    0 ≤ 2 * |1 - t| ^ p + (2 : ℝ) ^ p), one_div_mul_cancel hp.ne', Real.rpow_one]

/-- The denominator of the cyclic ratio is strictly positive for `p > 1`. -/
theorem cyclic_denominator_pos {p t : ℝ} (hp : 1 < p) (ht : 0 ≤ t) :
    0 < 6 * cyclicA p t - 3 * cyclicB p t := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have habs : |1 - t| ^ p ≤ 1 + t ^ p := by
    rcases le_total t 1 with h | h
    · have hpow := Real.rpow_le_rpow (abs_nonneg (1 - t))
        (show |1 - t| ≤ 1 by rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith) hp0.le
      rw [Real.one_rpow] at hpow
      linarith [Real.rpow_nonneg ht p]
    · have hpow := Real.rpow_le_rpow (abs_nonneg (1 - t))
        (show |1 - t| ≤ t by rw [abs_of_nonpos (sub_nonpos.mpr h)]; linarith) hp0.le
      linarith
  have htwo : (2 : ℝ) < (2 : ℝ) ^ p := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hp
  have hlt : cyclicB p t ^ p < (2 * cyclicA p t) ^ p := by
    rw [cyclicB_rpow hp0, Real.mul_rpow (by norm_num) (cyclicA_pos ht).le,
      cyclicA_rpow hp0 ht]
    nlinarith [Real.rpow_nonneg ht p]
  have h := (Real.rpow_lt_rpow_iff (cyclicB_nonneg p t)
    (mul_nonneg (by norm_num) (cyclicA_pos ht).le) hp0).mp hlt
  linarith

/-- `cyclicA p` is continuous in `t`. -/
theorem continuous_cyclicA {p : ℝ} (hp : 0 < p) : Continuous (cyclicA p) := by
  exact ((Real.continuous_rpow_const hp.le).add continuous_const).rpow_const
    (fun _ ↦ Or.inr (one_div_nonneg.mpr hp.le))

/-- `cyclicB p` is continuous in `t`. -/
theorem continuous_cyclicB {p : ℝ} (hp : 0 < p) : Continuous (cyclicB p) := by
  apply Continuous.rpow_const _ (fun _ ↦ Or.inr (one_div_nonneg.mpr hp.le))
  exact (continuous_const.mul
    ((continuous_const.sub continuous_id).abs.rpow_const
      (fun _ ↦ Or.inr hp.le))).add continuous_const

/-- `cyclicRatio p` is continuous on `[0, ∞)`. -/
theorem continuousOn_cyclicRatio {p : ℝ} (hp : 1 < p) :
    ContinuousOn (cyclicRatio p) (Set.Ici 0) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  apply ContinuousOn.div
  · exact ((continuous_const.mul (continuous_cyclicA hp0)).sub
      (continuous_const.mul (continuous_const.sub continuous_id).abs)).continuousOn
  · exact ((continuous_const.mul (continuous_cyclicA hp0)).sub
      (continuous_const.mul (continuous_cyclicB hp0))).continuousOn
  · intro t ht
    exact (cyclic_denominator_pos hp ht).ne'

/-- The cyclic constant is attained at some `t ∈ [1/2, 2]`. -/
theorem cyclic_maximum_attained {p : ℝ} (hp : 1 < p) :
    ∃ t ∈ Set.Icc (1 / 2 : ℝ) 2, cyclicRatio p t = cyclicConstant p := by
  have hc := (continuousOn_cyclicRatio hp).mono
    (show Set.Icc (1 / 2 : ℝ) 2 ⊆ Set.Ici 0 from fun t ht ↦ by
      simp only [Set.mem_Ici]; linarith [ht.1])
  obtain ⟨t, ht, heq⟩ := isCompact_Icc.exists_sSup_image_eq
    (Set.nonempty_Icc.mpr (by norm_num : (1 / 2 : ℝ) ≤ 2)) hc
  exact ⟨t, ht, heq.symm⟩

/-- Every cyclic ratio on `[1/2, 2]` is at most `cyclicConstant p`. -/
theorem cyclicRatio_le_constant {p t : ℝ} (hp : 1 < p)
    (ht : t ∈ Set.Icc (1 / 2 : ℝ) 2) : cyclicRatio p t ≤ cyclicConstant p := by
  have hc := (continuousOn_cyclicRatio hp).mono
    (show Set.Icc (1 / 2 : ℝ) 2 ⊆ Set.Ici 0 from fun s hs ↦ by
      simp only [Set.mem_Ici]; linarith [hs.1])
  exact le_csSup (isCompact_Icc.image_of_continuousOn hc).bddAbove
    (Set.mem_image_of_mem (cyclicRatio p) ht)

/-- At `t = 2`, the cyclic ratio equals 1. -/
theorem cyclicRatio_two (p : ℝ) : cyclicRatio p 2 = 1 := by
  have hA : 0 < cyclicA p 2 := cyclicA_pos (by norm_num)
  have hB : cyclicB p 2 = cyclicA p 2 := by
    norm_num [cyclicA, cyclicB, add_comm]
  rw [cyclicRatio, hB]
  norm_num only [sub_self, abs_zero, mul_zero, sub_zero]
  have hden : 6 * cyclicA p 2 - 3 * cyclicA p 2 = 3 * cyclicA p 2 := by ring
  rw [hden, div_self (by positivity)]

/-- The cyclic constant is at least 1. -/
theorem one_le_cyclicConstant {p : ℝ} (hp : 1 < p) : 1 ≤ cyclicConstant p := by
  rw [← cyclicRatio_two p]
  exact cyclicRatio_le_constant hp (by norm_num)


end HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.DiagonalCutoff4

theorem cyclicA_eq_norm {p t : ℝ} (ht : 0 ≤ t) :
    cyclicA p t = lpNorm p ![t,1,1] := by
  simp only [cyclicA,lpNorm,Fin.sum_univ_three]
  congr 1
  change t^p+2=‖t‖^p+‖(1:ℝ)‖^p+‖(1:ℝ)‖^p
  simp [Real.norm_eq_abs,abs_of_nonneg ht]
  ring

theorem cyclicB_eq_norm (p t : ℝ) :
    cyclicB p t = lpNorm p ![2,1-t,1-t] := by
  simp only [cyclicB,lpNorm,Fin.sum_univ_three]
  congr 1
  change 2*|1-t|^p+2^p=‖(2:ℝ)‖^p+‖1-t‖^p+‖1-t‖^p
  norm_num only [Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
  ring

/-- A witness bound retaining the small positive tails in the pair norm. -/
theorem cyclicConstant_lower_from_bounds {p k t AU CU BL : ℝ}
    (hp : 1 < p) (ht : t ∈ Set.Icc (1/2 : ℝ) 2) (hk : 1/2 ≤ k)
    (hA : cyclicA p t ≤ AU) (hC : (3 : ℝ)^(1/p) ≤ CU) (hB : BL ≤ cyclicB p t)
    (hmargin : (6*k-3)*AU+CU*(2-t) < 3*k*BL) :
    k < cyclicConstant p := by
  have hden := cyclic_denominator_pos hp (show 0 ≤ t by linarith [ht.1])
  have h1 := mul_le_mul_of_nonneg_left hA (show 0 ≤ 6*k-3 by linarith)
  have h2 := mul_le_mul_of_nonneg_right hC (show 0 ≤ 2-t by linarith [ht.2])
  have h3 := mul_le_mul_of_nonneg_left hB (show 0 ≤ 3*k by linarith)
  have hratio : k < cyclicRatio p t := by
    rw [cyclicRatio,abs_of_nonneg (show 0 ≤ 2-t by linarith [ht.2]),lt_div_iff₀ hden]
    nlinarith only [h1,h2,h3,hmargin]
  exact hratio.trans_le (cyclicRatio_le_constant hp ht)

/-- An affine supporting line for the singleton norm and a uniform pair cap
give a one-dimensional interval bound for the cyclic quotient. -/
theorem cyclicRatio_upper_from_affine {p t K alpha beta CL BU : ℝ}
    (hp : 1 < p) (ht : t ∈ Set.Icc (1/2 : ℝ) 2) (hK : 1/2 ≤ K)
    (hA : alpha*t+beta ≤ cyclicA p t) (hC : CL ≤ (3 : ℝ)^(1/p))
    (hB : cyclicB p t ≤ BU)
    (hmargin : 3*K*BU ≤ (6*K-3)*(alpha*t+beta)+CL*(2-t)) :
    cyclicRatio p t ≤ K := by
  have hden := cyclic_denominator_pos hp (show 0 ≤ t by linarith [ht.1])
  have h1 := mul_le_mul_of_nonneg_left hA (show 0 ≤ 6*K-3 by linarith)
  have h2 := mul_le_mul_of_nonneg_right hC (show 0 ≤ 2-t by linarith [ht.2])
  have h3 := mul_le_mul_of_nonneg_left hB (show 0 ≤ 3*K by linarith)
  rw [cyclicRatio,abs_of_nonneg (show 0 ≤ 2-t by linarith [ht.2]),div_le_iff₀ hden]
  nlinarith only [h1,h2,h3,hmargin]

theorem cyclicConstant_upper_of_ratios {p K : ℝ} (hp : 1 < p)
    (h : ∀ t ∈ Set.Icc (1/2 : ℝ) 2, cyclicRatio p t ≤ K) :
    cyclicConstant p ≤ K := by
  obtain ⟨t,ht,he⟩ := cyclic_maximum_attained hp
  rw [← he]
  exact h t ht

theorem cyclicA_cap_from_power {p a t C : ℝ}
    (hp : 0 < p) (ha : 0 ≤ a) (hap : a ≤ p)
    (ht : 0 ≤ t) (htC : t ≤ C) (hC : 1 ≤ C)
    (hbudget : t^a+2 ≤ C^a) : cyclicA p t ≤ C := by
  rw [cyclicA_eq_norm ht]
  apply norm_cap_power_sum hp ha hap (by linarith)
  · intro i; fin_cases i <;> simp [abs_of_nonneg ht] <;> linarith
  · simp [Fin.sum_univ_three,abs_of_nonneg ht]
    nlinarith only [hbudget]

theorem cyclicB_cap_from_power {p a t H C : ℝ}
    (hp : 0 < p) (ha : 0 ≤ a) (hap : a ≤ p)
    (hH : 0 ≤ H) (hHC : H ≤ C) (hC : 2 ≤ C) (ht : |1-t| ≤ H)
    (hbudget : (2 : ℝ)^a+2*H^a ≤ C^a) : cyclicB p t ≤ C := by
  rw [cyclicB_eq_norm]
  apply norm_cap_power_sum hp ha hap (by linarith)
  · intro i; fin_cases i <;> simp <;> linarith
  · have htail := Real.rpow_le_rpow (abs_nonneg (1-t)) ht ha
    simp [Fin.sum_univ_three]
    nlinarith only [htail,hbudget]

end HlawkaSchatten.DiagonalCutoff4
namespace HlawkaSchatten.DiagonalCutoff4
def permutation3 : Fin 6 → Equiv.Perm (Fin 3) := ![
  Equiv.refl _, Equiv.swap 1 2, Equiv.swap 0 1,
  (Equiv.swap 1 2).trans (Equiv.swap 0 1),
  (Equiv.swap 0 1).trans (Equiv.swap 1 2), Equiv.swap 0 2]

end HlawkaSchatten.DiagonalCutoff4
namespace HlawkaSchatten.DiagonalCutoff4
theorem lpNorm_antitone_exponent_three {p q : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (X : Fin 3 → ℝ) : lpNorm q X ≤ lpNorm p X := by
  by_cases hX : X = 0
  · simp [hX,lpNorm_zero (show 0 < p by linarith),lpNorm_zero (show 0 < q by linarith)]
  have hp₀ : 0 < p := by linarith
  have hN := lpNorm_pos hp₀ hX
  apply HlawkaSchatten.DiagonalCutoff12.norm_cap_of_power_budget (a := p)
    (hp₀.trans_le hpq) hp₀.le hpq hN.le (fun i => |X i| / lpNorm p X) X
  · intro i; positivity
  · intro i; apply (div_le_one hN).mpr
    simpa only [Real.norm_eq_abs] using norm_apply_le_lpNorm hp X i
  · intro i; rw [mul_div_cancel₀ _ hN.ne']
  · simp_rw [Real.div_rpow (abs_nonneg _) hN.le, ← Finset.sum_div]
    rw [lpNorm_rpow hp₀]
    simp only [Real.norm_eq_abs]
    have hm : (∑ i : Fin 3, |X i| ^ p) ≠ 0 := by
      rw [← show lpNorm p X ^ p = ∑ i : Fin 3, |X i| ^ p by simpa [Real.norm_eq_abs] using lpNorm_rpow hp₀ X]
      positivity
    rw [div_self hm]

end HlawkaSchatten.DiagonalCutoff4
end

section


/- Derivative facts adapted from the Prove2Me submissions 4753aff4-c621-4df6-9535-63c865f87fd0
   and de577b6b-0253-45ac-9b17-ccf002bb69a6. Authors Ezzeri Esa, bwdaugherty and Yuxuan Xu.
   Distributed under Apache-2.0. -/
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace HlawkaSchatten.DiagonalConstruction

variable {ι : Type*} [Fintype ι]

/-- The power sum is nonneg. -/
theorem powerSum_nonneg (p : ℝ) (v : ι → ℝ) : 0 ≤ powerSum p v :=
  Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (v i)) p

/-- The power sum equals the `p`-norm raised to `p`. -/
theorem powerSum_eq_lpNorm_rpow {p : ℝ} (hp : 0 < p) (v : ι → ℝ) :
    powerSum p v = lpNorm p v ^ p := by
  rw [lpNorm_rpow hp]
  rfl

/-- The power sum is strictly positive for nonzero `v`. -/
theorem powerSum_pos {p : ℝ} (hp : 0 < p) {v : ι → ℝ} (hv : v ≠ 0) : 0 < powerSum p v := by
  rw [powerSum_eq_lpNorm_rpow hp]
  exact Real.rpow_pos_of_pos (lpNorm_pos hp hv) p

omit [Fintype ι] in
private theorem abs_rpow_mul_sq {q : ℝ} (hq : 0 < q) (x : ℝ) :
    |x| ^ q * x ^ 2 = |x| ^ (q + 2) := by
  by_cases hx : x = 0
  · simp [hx, hq.ne', show q + 2 ≠ 0 by linarith]
  · rw [← sq_abs, ← Real.rpow_two, ← Real.rpow_add (abs_pos.mpr hx)]

/-- The quadratic form at `h = v` equals the power sum. -/
theorem powerQuad_self {p : ℝ} (hp : 2 < p) (v : ι → ℝ) :
    powerQuad p v v = powerSum p v := by
  unfold powerQuad powerSum
  apply Finset.sum_congr rfl
  intro i _
  simpa only [sub_add_cancel] using abs_rpow_mul_sq (by linarith : 0 < p - 2) (v i)

/-- The power residual decomposes into radial and tangential parts. -/
theorem powerResidual_eq {p : ℝ} (hp : 2 < p) (v h : ι → ℝ) (a : ℝ) :
    powerResidual p v h a = powerQuad p v h - 2 * a * powerPair p v h + a ^ 2 * powerSum p v := by
  rw [← powerQuad_self hp v]
  simp only [powerResidual, powerQuad, powerPair, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The optimal radial coefficient minimizes the residual. -/
theorem powerResidual_radial {p : ℝ} (hp : 2 < p) (v h : ι → ℝ) (hv : v ≠ 0) :
    powerResidual p v h (radialCoefficient p v h) =
      powerQuad p v h - powerPair p v h ^ 2 / powerSum p v := by
  rw [powerResidual_eq hp, radialCoefficient]
  field_simp [(powerSum_pos (by linarith : 0 < p) hv).ne']
  ring

/-- The residual at the optimal coefficient is minimal. -/
theorem powerResidual_min {p : ℝ} (hp : 2 < p) (v h : ι → ℝ) (hv : v ≠ 0) (a : ℝ) :
    powerResidual p v h (radialCoefficient p v h) ≤ powerResidual p v h a := by
  have hS := powerSum_pos (by linarith : 0 < p) hv
  rw [powerResidual_radial hp v h hv, powerResidual_eq hp]
  have hn := mul_nonneg hS.le (sq_nonneg (a - powerPair p v h / powerSum p v))
  have hmul : powerSum p v * (powerPair p v h / powerSum p v) = powerPair p v h :=
    mul_div_cancel₀ _ hS.ne'
  have hmul2 : powerSum p v * (powerPair p v h / powerSum p v) ^ 2 =
      powerPair p v h ^ 2 / powerSum p v := by field_simp
  nlinarith [congrArg (fun x : ℝ ↦ a * x) hmul]

/-- The power residual is nonneg. -/
theorem powerResidual_nonneg (p : ℝ) (v h : ι → ℝ) (a : ℝ) : 0 ≤ powerResidual p v h a :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg
    (Real.rpow_nonneg (abs_nonneg (v i)) (p - 2)) (sq_nonneg (h i - a * v i))

/-- The norm Hessian is nonneg for `p ≥ 1`. -/
theorem normHessian_nonneg {p : ℝ} (hp : 1 ≤ p) (v h : ι → ℝ) : 0 ≤ normHessian p v h :=
  mul_nonneg (mul_nonneg (sub_nonneg.mpr hp) (Real.rpow_nonneg (powerSum_nonneg p v) _))
    (powerResidual_nonneg p v h _)

/-- The norm Hessian is bounded by the power residual. -/
theorem normHessian_le_residual {p : ℝ} (hp : 2 < p) (v h : ι → ℝ) (hv : v ≠ 0) (a : ℝ) :
    normHessian p v h ≤ (p - 1) * powerSum p v ^ (1 / p - 1) * powerResidual p v h a := by
  exact mul_le_mul_of_nonneg_left (powerResidual_min hp v h hv a)
    (mul_nonneg (by linarith) (Real.rpow_nonneg (powerSum_nonneg p v) _))

omit [Fintype ι] in
private theorem hasDerivAt_abs_power_slope {p : ℝ} (hp : 2 < p) (x : ℝ) :
    HasDerivAt (fun x : ℝ ↦ |x| ^ (p - 2) * x) ((p - 1) * |x| ^ (p - 2)) x := by
  have hq : 0 < p-2 := by linarith
  by_cases hx : x = 0
  · subst x
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have he : (fun t : ℝ ↦ t⁻¹ • (|0+t|^(p-2)*(0+t)-|0|^(p-2)*0)) =
        (fun t : ℝ ↦ |t|^(p-2)) := by
      funext t
      by_cases ht : t = 0
      · simp [ht,Real.zero_rpow hq.ne']
      · simp only [zero_add,mul_zero,sub_zero,smul_eq_mul]
        field_simp
    rw [he]
    have hc : ContinuousAt (fun t : ℝ ↦ |t|^(p-2)) 0 :=
      continuousAt_id.abs.rpow_const (Or.inr hq.le)
    simpa [Real.zero_rpow hq.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
  · have h := ((hasDerivAt_abs hx).rpow_const (p := p-2)
      (Or.inl (abs_pos.mpr hx).ne')).mul (hasDerivAt_id x)
    have he : |x|^(p-2-1)*|x| = |x|^(p-2) := by
      rw [← Real.rpow_add_one (abs_pos.mpr hx).ne']
      congr 1
      ring
    have hsign : (SignType.sign x : ℝ)*x = |x| := by
      rcases lt_or_gt_of_ne hx with hn | hp
      · simp [hn, abs_of_neg hn]
      · simp [hp, abs_of_pos hp]
    have hd : ((SignType.sign x : ℝ)*(p-2)*|x|^(p-2-1))*x+|x|^(p-2)*1 =
        (p-1)*|x|^(p-2) := by
      calc
        _ = (p-2)*(|x|^(p-2-1)*((SignType.sign x : ℝ)*x))+|x|^(p-2) := by ring
        _ = (p-1)*|x|^(p-2) := by rw [hsign,he]; ring
    convert! h using 1
    simpa only [id_eq] using hd.symm


/-- Differentiability of the power sum along a line. -/
theorem hasDerivAt_powerSum_line {p : ℝ} (hp : 1 < p) (v h : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ powerSum p (v + s • h))
      (p * powerPair p (v + t • h) h) t := by
  have hi (i : ι) : HasDerivAt (fun s : ℝ ↦ |v i + s * h i| ^ p)
      (p * |v i + t * h i| ^ (p - 2) * (v i + t * h i) * h i) t := by
    simpa only [one_mul, id_eq, Function.comp_def] using
      (hasDerivAt_abs_rpow _ hp).comp t (((hasDerivAt_id t).mul_const (h i)).const_add (v i))
  simpa only [powerSum, powerPair, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    mul_assoc] using HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ hi i)

/-- Differentiability of the first-order form along a line. -/
theorem hasDerivAt_powerPair_line {p : ℝ} (hp : 2 < p) (v h : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ powerPair p (v + s • h) h)
      ((p - 1) * powerQuad p (v + t • h) h) t := by
  have hi (i : ι) := ((hasDerivAt_abs_power_slope hp (v i + t * h i)).comp t
    (((hasDerivAt_id t).mul_const (h i)).const_add (v i))).mul_const (h i)
  simpa only [powerPair, powerQuad, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    pow_two, mul_assoc, Function.comp_def, id_eq, one_mul] using
      HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ hi i)

/-- Differentiability of the `p`-norm along a line. -/
theorem hasDerivAt_lpNorm_line {p : ℝ} (hp : 1 < p) (v h : ι → ℝ) (t : ℝ)
    (hv : v + t • h ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ lpNorm p (v + s • h)) (normSlope p (v + t • h) h) t := by
  have hp0 := zero_lt_one.trans hp
  have hh := (hasDerivAt_powerSum_line hp v h t).rpow_const (p := 1 / p)
    (Or.inl (powerSum_pos hp0 hv).ne')
  have he : p * powerPair p (v + t • h) h * (1 / p) * powerSum p (v + t • h) ^ (1 / p - 1) =
      normSlope p (v + t • h) h := by
    unfold normSlope
    field_simp
  convert hh using 1
  · rfl
  · exact he.symm

/-- Differentiability of the norm slope along a line. -/
theorem hasDerivAt_normSlope_line {p : ℝ} (hp : 2 < p) (v h : ι → ℝ) (t : ℝ)
    (hv : v + t • h ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ normSlope p (v + s • h) h) (normHessian p (v + t • h) h) t := by
  have hp0 : 0 < p := by linarith
  have hS := powerSum_pos hp0 hv
  have hh := ((hasDerivAt_powerSum_line (by linarith) v h t).rpow_const (p := 1 / p - 1)
    (Or.inl hS.ne')).mul (hasDerivAt_powerPair_line hp v h t)
  have hpow : powerSum p (v + t • h) ^ (1 / p - 1 - 1) =
      powerSum p (v + t • h) ^ (1 / p - 1) / powerSum p (v + t • h) := by
    rw [Real.rpow_sub hS, Real.rpow_one]
  have he : (p * powerPair p (v + t • h) h * (1 / p - 1) *
      powerSum p (v + t • h) ^ (1 / p - 1 - 1)) * powerPair p (v + t • h) h +
      powerSum p (v + t • h) ^ (1 / p - 1) * ((p - 1) * powerQuad p (v + t • h) h) =
        normHessian p (v + t • h) h := by
    rw [normHessian, powerResidual_radial (by linarith) _ _ hv, hpow]
    field_simp
    ring
  rwa [he] at hh

/-- The first-order form with a radial correction. -/
theorem powerPair_sub_smul {p : ℝ} (hp : 2 < p) (v h : ι → ℝ) (a : ℝ) :
    powerPair p v (h - a • v) = powerPair p v h - a * powerSum p v := by
  rw [← powerQuad_self hp v]
  simp only [powerPair, powerQuad, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The norm Hessian with a radial correction. -/
theorem normHessian_sub_smul {p : ℝ} (hp : 2 < p) (v h : ι → ℝ) (hv : v ≠ 0) (a : ℝ) :
    normHessian p v (h - a • v) = normHessian p v h := by
  simp only [normHessian, powerResidual_radial hp v _ hv, powerPair_sub_smul hp]
  congr 1
  have hquad : powerQuad p v (h - a • v) = powerResidual p v h a := rfl
  rw [hquad, powerResidual_eq hp]
  field_simp [(powerSum_pos (by linarith : 0 < p) hv).ne']
  ring

/-- The `(p-1)/p`-th power of the power sum root. -/
theorem powerSum_root_pred {p : ℝ} (hp : 0 < p) (v : ι → ℝ) :
    powerSum p v ^ (1 / p - 1) = (lpNorm p v ^ (p - 1))⁻¹ := by
  rw [powerSum_eq_lpNorm_rpow hp, ← Real.rpow_mul (lpNorm_nonneg p v),
    show p * (1 / p - 1) = -(p - 1) by field_simp; ring,
    Real.rpow_neg (lpNorm_nonneg p v)]

/-- The norm Hessian as a ratio of quadratic form to power sum. -/
theorem normHessian_eq_div {p : ℝ} (hp : 0 < p) (v h : ι → ℝ) :
    normHessian p v h = (p - 1) / lpNorm p v ^ (p - 1) *
      powerResidual p v h (radialCoefficient p v h) := by
  rw [normHessian, powerSum_root_pred hp]
  rfl

end HlawkaSchatten.DiagonalConstruction

namespace HlawkaSchatten.DiagonalRealBundle
open HlawkaSchatten.DiagonalConstruction
theorem totalTriple_eq (X : Triple) : totalTriple X = X 0 + X 1 + X 2 := by
  simp [totalTriple, Fin.sum_univ_three]
/-- The deficit expressed in terms of power sums. -/
theorem tripleDeficit_eq_sums (p K : ℝ) (X : Triple) :
    tripleDeficit p K X = (2 * K - 1) * (∑ j, lpNorm p (X j)) +
      lpNorm p (totalTriple X) - K * (∑ j, lpNorm p (pairTriple X j)) := by
  simp only [tripleDeficit, hlawkaDeficit, totalTriple_eq, pairTriple, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

/-- The total of a linearly perturbed triple. -/
theorem totalTriple_add_smul (X Z : Triple) (t : ℝ) :
    totalTriple (X + t • Z) = totalTriple X + t • totalTriple Z := by
  simp [totalTriple, Finset.sum_add_distrib, Finset.smul_sum]

/-- The pairs of a linearly perturbed triple. -/
theorem pairTriple_add_smul (X Z : Triple) (t : ℝ) :
    pairTriple (X + t • Z) = pairTriple X + t • pairTriple Z := by
  ext j i
  fin_cases j <;> simp [pairTriple] <;> ring

/-- Differentiability of the deficit along a line. -/
theorem hasDerivAt_tripleDeficit_line {p : ℝ} (hp : 1 < p) (K : ℝ) (X Z : Triple) (t : ℝ)
    (hcol0 : ∀ j, (X + t • Z) j ≠ 0)
    (htotal0 : totalTriple (X + t • Z) ≠ 0)
    (hpair0 : ∀ j, pairTriple (X + t • Z) j ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ tripleDeficit p K (X + s • Z))
      (deficitSlope p K (X + t • Z) Z) t := by
  have hcol (j : Fin 3) := hasDerivAt_lpNorm_line hp (X j) (Z j) t
    (hcol0 j)
  have htotal := hasDerivAt_lpNorm_line hp (totalTriple X) (totalTriple Z) t
    (by rw [← totalTriple_add_smul]; exact htotal0)
  have hpair (j : Fin 3) := hasDerivAt_lpNorm_line hp (pairTriple X j) (pairTriple Z j) t
    (by change (pairTriple X + t • pairTriple Z) j ≠ 0
        rw [← pairTriple_add_smul]; exact hpair0 j)
  have h := (((HasDerivAt.fun_sum (u := Finset.univ) (fun j _ ↦ hcol j)).const_mul (2 * K - 1)).add
    htotal).sub ((HasDerivAt.fun_sum (u := Finset.univ) (fun j _ ↦ hpair j)).const_mul K)
  convert! h using 1 <;>
    simp only [tripleDeficit_eq_sums, deficitSlope, totalTriple_add_smul, pairTriple_add_smul,
      Pi.add_apply, Pi.smul_apply]
  rfl

/-- Differentiability of the deficit slope along a line. -/
theorem hasDerivAt_deficitSlope_line {p : ℝ} (hp : 2 < p) (K : ℝ) (X Z : Triple) (t : ℝ)
    (hcol0 : ∀ j, (X + t • Z) j ≠ 0)
    (htotal0 : totalTriple (X + t • Z) ≠ 0)
    (hpair0 : ∀ j, pairTriple (X + t • Z) j ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ deficitSlope p K (X + s • Z) Z)
      (deficitHessian p K (X + t • Z) Z) t := by
  have hcol (j : Fin 3) := hasDerivAt_normSlope_line hp (X j) (Z j) t
    (hcol0 j)
  have htotal := hasDerivAt_normSlope_line hp (totalTriple X) (totalTriple Z) t
    (by rw [← totalTriple_add_smul]; exact htotal0)
  have hpair (j : Fin 3) := hasDerivAt_normSlope_line hp (pairTriple X j) (pairTriple Z j) t
    (by change (pairTriple X + t • pairTriple Z) j ≠ 0
        rw [← pairTriple_add_smul]; exact hpair0 j)
  have h := (((HasDerivAt.fun_sum (u := Finset.univ) (fun j _ ↦ hcol j)).const_mul (2 * K - 1)).add
    htotal).sub ((HasDerivAt.fun_sum (u := Finset.univ) (fun j _ ↦ hpair j)).const_mul K)
  convert! h using 1 <;>
    simp only [deficitSlope, deficitHessian, totalTriple_add_smul, pairTriple_add_smul,
      Pi.add_apply, Pi.smul_apply]
  rfl

/-- Continuity of the deficit functional. -/
theorem continuous_tripleDeficit {p : ℝ} (hp : 0 < p) (K : ℝ) :
    Continuous (tripleDeficit p K) := by
  have hc (j : Fin 3) : Continuous (fun X : Triple ↦ lpNorm p (X j)) :=
    (continuous_lpNorm hp).comp (continuous_apply j)
  have ht : Continuous (fun X : Triple ↦ lpNorm p (X 0 + X 1 + X 2)) :=
    (continuous_lpNorm hp).comp
      (((continuous_apply 0).add (continuous_apply 1)).add (continuous_apply 2))
  have hpairs (j k : Fin 3) : Continuous (fun X : Triple ↦ lpNorm p (X j + X k)) :=
    (continuous_lpNorm hp).comp ((continuous_apply j).add (continuous_apply k))
  exact ((continuous_const.mul (((hc 0).add (hc 1)).add (hc 2))).add ht).sub
    (continuous_const.mul (((hpairs 0 1).add (hpairs 0 2)).add (hpairs 1 2)))
end HlawkaSchatten.DiagonalRealBundle

open scoped BigOperators
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.HessianCertificate

noncomputable def crossSquare (p : ℝ) (v z : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  |v i|^(p-2)*|v j|^(p-2)*(v i*z j-v j*z i)^2

noncomputable def crossSum (p : ℝ) (v z : Fin 3 → ℝ) : ℝ :=
  crossSquare p v z 0 1+crossSquare p v z 0 2+crossSquare p v z 1 2

theorem crossSum_eq {p : ℝ} (hp : 2 < p) (v z : Fin 3 → ℝ) :
    crossSum p v z = powerSum p v*powerQuad p v z-powerPair p v z^2 := by
  rw [← powerQuad_self hp v]
  simp only [crossSum,crossSquare,powerQuad,powerPair,Fin.sum_univ_three]
  ring

theorem normHessian_cross {p : ℝ} (hp : 2 < p) (v z : Fin 3 → ℝ) (hv : v ≠ 0) :
    normHessian p v z = (p-1)*(crossSum p v z / powerSum p v^(2-1/p)) := by
  have hs := powerSum_pos (by linarith only [hp] : 0 < p) hv
  have hres : powerResidual p v z (radialCoefficient p v z) = crossSum p v z/powerSum p v := by
    rw [powerResidual_radial hp v z hv,crossSum_eq hp]
    field_simp [hs.ne']
  rw [normHessian,hres]
  have hpow : powerSum p v^(1/p-1) / powerSum p v = 1 / powerSum p v^(2-1/p) := by
    calc
      _ = powerSum p v^(1/p-1-1) := by rw [Real.rpow_sub hs (1/p-1) 1,Real.rpow_one]
      _ = powerSum p v^(-(2-1/p)) := by congr 1; ring
      _ = _ := by simp only [Real.rpow_neg hs.le,one_div]
  calc
    _ = (p-1)*(crossSum p v z*(powerSum p v^(1/p-1)/powerSum p v)) := by ring
    _ = _ := by rw [hpow]; ring

theorem square_lower {e a b : ℝ} (he : 0 < e) :
    (1-e)*a^2 - (1/e-1)*b^2 ≤ (a+b)^2 := by
  refine le_of_sub_nonneg ?_
  apply nonneg_of_mul_nonneg_left _ he
  calc
    _ = (e*a+b)^2 := by field_simp [he.ne']; ring
    _ ≥ 0 := sq_nonneg _

theorem square_upper {e a b : ℝ} (he : 0 < e) :
    (a+b)^2 ≤ (1+e)*a^2+(1+1/e)*b^2 := by
  refine le_of_sub_nonneg ?_
  apply nonneg_of_mul_nonneg_left _ he
  calc
    _ = (e*a-b)^2 := by field_simp [he.ne']; ring
    _ ≥ 0 := sq_nonneg _

theorem square_center_error {x y u v rx ry : ℝ}
    (hx : |x| ≤ rx) (hy : |y| ≤ ry) :
    (x*u-y*v)^2 ≤ (rx+ry)*(rx*u^2+ry*v^2) := by
  have hrx : 0 ≤ rx := (abs_nonneg _).trans hx
  have hry : 0 ≤ ry := (abs_nonneg _).trans hy
  have habs : |x*u-y*v| ≤ rx*|u|+ry*|v| := by
    apply (abs_sub_le (x*u) 0 (y*v)).trans
    simp only [sub_zero,zero_sub,abs_neg,abs_mul]
    gcongr
  have hsq := (sq_le_sq₀ (abs_nonneg (x*u-y*v)) (by positivity)).mpr habs
  rw [sq_abs] at hsq
  apply hsq.trans
  apply le_of_sub_nonneg
  calc
    _ = rx*ry*(|u|-|v|)^2 := by
      rw [← sq_abs u,← sq_abs v]
      ring
    _ ≥ 0 := by positivity

end HlawkaSchatten.HessianCertificate
end

section

open scoped BigOperators
open HlawkaSchatten.MatrixCertificate HlawkaSchatten.HessianCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

theorem quadratic_rank_one {n : ℕ} (c : ℝ) (v x : Fin n → ℝ) :
    quadratic (fun i j => c*v i*v j) x=c*(∑ i,v i*x i)^2 := by
  simp only [pow_two,quadratic,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem quadratic_rounding_error {n : ℕ} (E : Fin n → Fin n → ℝ)
    (hE : ∀ i j, |E i j|≤1) (x : Fin n → ℝ) :
    -((n:ℝ)*(∑ i,(x i)^2))≤quadratic E x := by
  have point (i j : Fin n) : -(|x i| * |x j|)≤E i j*x i*x j := by
    have e : |E i j*x i*x j|≤|x i| * |x j| := by
      simp only [abs_mul]
      exact mul_le_mul_of_nonneg_right
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (hE i j) (abs_nonneg (x i)))
        (abs_nonneg (x j))
    exact (neg_le_neg e).trans (neg_abs_le _)
  have H := Finset.sum_le_sum (s:=Finset.univ) (fun i (_ : i∈Finset.univ) =>
    Finset.sum_le_sum (s:=Finset.univ) (fun j (_ : j∈Finset.univ) => point i j))
  have G := Finset.sum_mul_sq_le_sq_mul_sq (s:=Finset.univ)
    (fun _ : Fin n => (1:ℝ)) (fun i => |x i|)
  have G' : (∑ i,|x i|)^2≤(n:ℝ)*(∑ i,(x i)^2) := by
    simpa only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one,sq_abs] using G
  calc
    _ ≤ -((∑ i,|x i|)^2) := neg_le_neg G'
    _ = ∑ i,∑ j,-(|x i| * |x j|) := by
      simp only [pow_two,Finset.sum_mul,Finset.mul_sum,Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
    _ ≤ quadratic E x := H

theorem integer_padded_quadratic_nonneg {n : ℕ} {scale : ℝ} (hs : 0<scale)
    (M : Fin n → Fin n → ℝ) (A : Fin n → Fin n → ℤ)
    (hA : ∀ i j,A i j=A j i) (hRound : ∀ i j,|scale*M i j-(A i j : ℝ)|≤1)
    (hCheck : check n (fun i j => A i j-(if i=j then (n:ℤ) else 0))=true)
    (x : Fin n → ℝ) : 0≤quadratic M x := by
  let B (i j : Fin n) := A i j-(if i=j then (n:ℤ) else 0)
  have hB (i j : Fin n) : B i j=B j i := by
    simp only [B,hA i j]
    by_cases h : i=j
    · subst j; rfl
    · simp only [if_neg h,if_neg (Ne.symm h)]
  have SPD := sound n B hB hCheck x
  have Error := quadratic_rounding_error (fun i j => scale*M i j-(A i j : ℝ)) hRound x
  have hDiag : (∑ i,∑ j, (if i=j then (n:ℝ) else 0)*x i*x j)=(n:ℝ)*(∑ i,(x i)^2) := by
    simp only [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hSPD : 0≤quadratic (fun i j => (A i j : ℝ)) x-(n:ℝ)*(∑ i,(x i)^2) := by
    unfold quadratic at SPD ⊢
    simp only [B,Int.cast_sub,Int.cast_ite,Int.cast_natCast,Int.cast_zero,sub_mul,
      Finset.sum_sub_distrib,hDiag] at SPD
    exact SPD
  have hError : -((n:ℝ)*(∑ i,(x i)^2))≤scale*quadratic M x-quadratic (fun i j => (A i j : ℝ)) x := by
    unfold quadratic at Error ⊢
    simp only [sub_mul,Finset.sum_sub_distrib] at Error
    simp only [Finset.mul_sum,mul_assoc] at Error ⊢
    exact Error
  exact nonneg_of_mul_nonneg_right (by linarith only [hSPD,hError]) hs

private theorem split_cross_error {v₀ v₁ c₀ c₁ z₀ z₁ r₀ r₁ : ℝ}
    (h₀ : |v₀-c₀|≤r₀) (h₁ : |v₁-c₁|≤r₁) :
    ((v₀*z₁-v₁*z₀)-(c₀*z₁-c₁*z₀))^2≤(r₀+r₁)*(r₀*z₁^2+r₁*z₀^2) := by
  have H := square_center_error (u:=z₁) (v:=z₀) h₀ h₁
  rw [show (v₀*z₁-v₁*z₀)-(c₀*z₁-c₁*z₀)=(v₀-c₀)*z₁-(v₁-c₁)*z₀ by ring]
  exact H

theorem cross_square_interval_lower {v₀ v₁ c₀ c₁ z₀ z₁ r₀ r₁ ε gain bound : ℝ}
    (h₀ : |v₀-c₀|≤r₀) (h₁ : |v₁-c₁|≤r₁) (hε : 0<ε) (hε₁ : ε≤1)
    (hb : 0≤bound) (hg : bound≤gain) :
    bound*((1-ε)*(c₀*z₁-c₁*z₀)^2-(1/ε-1)*(r₀+r₁)*(r₀*z₁^2+r₁*z₀^2))≤
      gain*(v₀*z₁-v₁*z₀)^2 := by
  have E := split_cross_error (z₀:=z₀) (z₁:=z₁) h₀ h₁
  have hLoss : 0≤1/ε-1 := sub_nonneg.mpr ((le_div_iff₀ hε).mpr (by simpa using hε₁))
  have Q := square_lower (a:=c₀*z₁-c₁*z₀) (b:=(v₀*z₁-v₁*z₀)-(c₀*z₁-c₁*z₀)) hε
  rw [add_sub_cancel] at Q
  apply le_trans _ (mul_le_mul_of_nonneg_right hg (sq_nonneg _))
  apply mul_le_mul_of_nonneg_left _ hb
  linarith only [Q,mul_le_mul_of_nonneg_left E hLoss]

theorem cross_square_interval_upper {v₀ v₁ c₀ c₁ z₀ z₁ r₀ r₁ ε gain bound : ℝ}
    (h₀ : |v₀-c₀|≤r₀) (h₁ : |v₁-c₁|≤r₁) (hε : 0<ε)
    (hg : 0≤gain) (hb : gain≤bound) :
    gain*(v₀*z₁-v₁*z₀)^2≤
      bound*((1+ε)*(c₀*z₁-c₁*z₀)^2+(1+1/ε)*(r₀+r₁)*(r₀*z₁^2+r₁*z₀^2)) := by
  have E := split_cross_error (z₀:=z₀) (z₁:=z₁) h₀ h₁
  have hLoss : 0≤1+1/ε := by positivity
  have Q := square_upper (a:=c₀*z₁-c₁*z₀) (b:=(v₀*z₁-v₁*z₀)-(c₀*z₁-c₁*z₀)) hε
  rw [add_sub_cancel] at Q
  refine (mul_le_mul_of_nonneg_right hb (sq_nonneg _)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (hg.trans hb)
  linarith only [Q,mul_le_mul_of_nonneg_left E hLoss]


end HlawkaSchatten.MiddlePrimal
end

section

open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def logScale : ℕ := 10^32

private theorem logScale_pos : 0<logScale := by decide

private theorem logScale_real_pos : 0<(logScale:ℝ) := by exact_mod_cast logScale_pos

def ceilDiv (a b : ℕ) : ℕ := (a+b-1)/b

private theorem le_ceilDiv_mul (a b : ℕ) (hb : 0<b) : a≤ceilDiv a b*b := by
  have h₁ := Nat.mod_lt (a+b-1) hb
  have h₂ := Nat.mod_add_div' (a+b-1) b
  unfold ceilDiv
  omega

private theorem floorDiv_real (a b : ℕ) (hb : 0<b) :
    ((a/b:ℕ):ℝ)≤(a:ℝ)/b := by
  rw [le_div_iff₀ (show (0:ℝ)<b by exact_mod_cast hb)]
  exact_mod_cast Nat.div_mul_le_self a b

private theorem ceilDiv_real (a b : ℕ) (hb : 0<b) :
    (a:ℝ)/b≤(ceilDiv a b:ℝ) := by
  rw [div_le_iff₀ (show (0:ℝ)<b by exact_mod_cast hb)]
  exact_mod_cast le_ceilDiv_mul a b hb

private noncomputable abbrev logScaled (a : ℕ) : ℝ := (a:ℝ)/logScale

private theorem scaledFloor (a b : ℕ) (hb : 0<b) :
    logScaled (a*logScale/b)≤(a:ℝ)/b := by
  calc
    _ ≤ (((a*logScale:ℕ):ℝ)/b)/logScale :=
      div_le_div_of_nonneg_right (floorDiv_real (a*logScale) b hb) logScale_real_pos.le
    _ = _ := by push_cast; field_simp [logScale_real_pos.ne']

private theorem scaledCeil (a b : ℕ) (hb : 0<b) :
    (a:ℝ)/b≤logScaled (ceilDiv (a*logScale) b) := by
  calc
    _ = (((a*logScale:ℕ):ℝ)/b)/logScale := by
      push_cast
      field_simp [logScale_real_pos.ne']
    _ ≤ _ := div_le_div_of_nonneg_right (ceilDiv_real (a*logScale) b hb) logScale_real_pos.le

private theorem scaledFloorMul (a b : ℕ) :
    logScaled (a*b/logScale)≤logScaled a*logScaled b := by
  calc
    _ ≤ (((a*b:ℕ):ℝ)/logScale)/logScale :=
      div_le_div_of_nonneg_right (floorDiv_real (a*b) logScale logScale_pos) logScale_real_pos.le
    _ = _ := by push_cast; ring

private theorem scaledCeilMul (a b : ℕ) :
    logScaled a*logScaled b≤logScaled (ceilDiv (a*b) logScale) := by
  calc
    _ = (((a*b:ℕ):ℝ)/logScale)/logScale := by push_cast; ring
    _ ≤ _ := div_le_div_of_nonneg_right (ceilDiv_real (a*b) logScale logScale_pos) logScale_real_pos.le

def lowerLogPower (a b : ℕ) : ℕ → ℕ
  | 0 => a
  | n+1 => lowerLogPower a b n*b/logScale

def upperLogPower (a b : ℕ) : ℕ → ℕ
  | 0 => a
  | n+1 => ceilDiv (upperLogPower a b n*b) logScale

private theorem lowerLogPower_sound {a b : ℕ} {r : ℝ} (hr : 0≤r)
    (ha : logScaled a≤r) (hb : logScaled b≤r^2) (j : ℕ) :
    logScaled (lowerLogPower a b j)≤r^(2*j+1) := by
  induction j with
  | zero => simpa [lowerLogPower] using ha
  | succ j ih =>
    rw [lowerLogPower,show 2*(j+1)+1=(2*j+1)+2 by omega,pow_add]
    exact (scaledFloorMul _ _).trans (mul_le_mul ih hb (by positivity) (by positivity))

private theorem upperLogPower_sound {a b : ℕ} {r : ℝ} (hr : 0≤r)
    (ha : r≤logScaled a) (hb : r^2≤logScaled b) (j : ℕ) :
    r^(2*j+1)≤logScaled (upperLogPower a b j) := by
  induction j with
  | zero => simpa [upperLogPower] using ha
  | succ j ih =>
    rw [upperLogPower,show 2*(j+1)+1=(2*j+1)+2 by omega,pow_add]
    exact (mul_le_mul ih hb (by positivity) (by positivity)).trans (scaledCeilMul _ _)

private theorem logTerm_floor (a b : ℕ) (hb : 0<b) :
    logScaled (2*a/b)≤2*logScaled a/b := by
  calc
    _ ≤ (((2*a:ℕ):ℝ)/b)/logScale :=
      div_le_div_of_nonneg_right (floorDiv_real (2*a) b hb) logScale_real_pos.le
    _ = _ := by push_cast; ring

private theorem logTerm_ceil (m a b : ℕ) (hb : 0<b) :
    (m:ℝ)*logScaled a/b≤logScaled (ceilDiv (m*a) b) := by
  calc
    _ = (((m*a:ℕ):ℝ)/b)/logScale := by push_cast; ring
    _ ≤ _ := div_le_div_of_nonneg_right (ceilDiv_real (m*a) b hb) logScale_real_pos.le

def normalizedLogBoundsWithTerms (n a b : ℕ) : ℕ × ℕ :=
  let lo := (a-b)*logScale/(a+b)
  let hi := ceilDiv ((a-b)*logScale) (a+b)
  let loSq := lo*lo/logScale
  let hiSq := ceilDiv (hi*hi) logScale
  (∑ j ∈ Finset.range n, 2*lowerLogPower lo loSq j/(2*j+1),
   (∑ j ∈ Finset.range n, ceilDiv (2*upperLogPower hi hiSq j) (2*j+1))+
           ceilDiv (9*upperLogPower hi hiSq n) 4)

theorem normalizedLogBoundsWithTerms_sound (n a b : ℕ) (hb : 0<b) (hba : b≤a) (hab : a≤2*b) :
    logScaled (normalizedLogBoundsWithTerms n a b).1≤Real.log ((a:ℝ)/b) ∧
      Real.log ((a:ℝ)/b)≤logScaled (normalizedLogBoundsWithTerms n a b).2 := by
  let r := ((a-b:ℕ):ℝ)/((a+b:ℕ):ℝ)
  let lo := (a-b)*logScale/(a+b)
  let hi := ceilDiv ((a-b)*logScale) (a+b)
  let ls := lo*lo/logScale
  let us := ceilDiv (hi*hi) logScale
  have hab_pos : 0<a+b := by omega
  have hr : 0≤r := by dsimp [r]; positivity
  have hA : (a:ℝ)≤2*(b:ℝ) := by exact_mod_cast hab
  have hB : (0:ℝ)<b := by exact_mod_cast hb
  have hA₀ : 0<(a:ℝ) := by exact_mod_cast (hb.trans_le hba)
  have hr₃ : r≤1/3 := by
    dsimp [r]
    rw [Nat.cast_sub hba,Nat.cast_add,div_le_iff₀ (add_pos hA₀ hB)]
    linarith only [hA]
  have hr₁ : r<1 := hr₃.trans_lt (by norm_num)
  have hratio : (1+r)/(1-r)=(a:ℝ)/b := by
    dsimp [r]
    rw [Nat.cast_sub hba,Nat.cast_add]
    field_simp [hB.ne']
    <;> ring
  have hlo : logScaled lo≤r := scaledFloor _ _ hab_pos
  have hhi : r≤logScaled hi := scaledCeil _ _ hab_pos
  have hls : logScaled ls≤r^2 := by
    rw [pow_two]
    exact (scaledFloorMul lo lo).trans (mul_le_mul hlo hlo (by positivity) hr)
  have hus : r^2≤logScaled us := by
    rw [pow_two]
    exact (mul_le_mul hhi hhi hr (by positivity)).trans (scaledCeilMul hi hi)
  have hLo (j : ℕ) : logScaled (2*lowerLogPower lo ls j/(2*j+1))≤
      2*(r^(2*j+1))/((2*j+1:ℕ):ℝ) := by
    exact (logTerm_floor _ _ (by omega)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (lowerLogPower_sound hr hlo hls j)
        (by norm_num)) (by positivity))
  have hHi (j : ℕ) : 2*(r^(2*j+1))/((2*j+1:ℕ):ℝ)≤
      logScaled (ceilDiv (2*upperLogPower hi us j) (2*j+1)) := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (upperLogPower_sound hr hhi hus j) (by norm_num)) (by positivity)).trans ?_
    exact logTerm_ceil 2 _ _ (by omega)
  have hmainder : 2*(r^(2*n+1)/(1-r^2))≤logScaled (ceilDiv (9*upperLogPower hi us n) 4) := by
    have hrsq : r^2≤(1/3:ℝ)^2 := by gcongr
    have hn : 0<1-r^2 := by linarith only [hrsq]
    have hp : 0≤r^(2*n+1) := pow_nonneg hr _
    have hf : (2:ℝ)/(1-r^2)≤9/4 := by
      rw [div_le_iff₀ hn]
      linarith only [hrsq]
    have hrat : 2*(r^(2*n+1)/(1-r^2)) ≤ 9*r^(2*n+1)/4 := by
      calc
        _ = (2/(1-r^2))*r^(2*n+1) := by ring
        _ ≤ (9/4)*r^(2*n+1) := mul_le_mul_of_nonneg_right hf hp
        _ = _ := by ring
    refine hrat.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (upperLogPower_sound hr hhi hus n) (by norm_num)) (by norm_num)).trans ?_)
    exact logTerm_ceil 9 _ 4 (by decide)
  have C₁ := Real.sum_range_le_log_div hr hr₁ n
  have C₂ := Real.log_div_le_sum_range_add hr hr₁ n
  rw [hratio] at C₁ C₂
  have H₁ := Finset.sum_le_sum (s:=Finset.range n) fun j _ => hLo j
  have H₂ := Finset.sum_le_sum (s:=Finset.range n) fun j _ => hHi j
  simp only [logScaled,← Finset.sum_div,← Nat.cast_sum] at H₁ H₂
  push_cast at H₁ H₂
  have C (j : ℕ) : 2*r^(2*j+1)/(2*(j:ℝ)+1)=2*(r^(2*j+1)/(2*(j:ℝ)+1)) := by ring
  simp_rw [C,← Finset.mul_sum] at H₁ H₂
  constructor
  · change logScaled (∑ j ∈ Finset.range n,2*lowerLogPower lo ls j/(2*j+1))≤_
    simp only [logScaled,Nat.cast_sum]
    linarith only [H₁,C₁]
  · change _≤logScaled ((∑ j ∈ Finset.range n,ceilDiv (2*upperLogPower hi us j) (2*j+1))+
        ceilDiv (9*upperLogPower hi us n) 4)
    simp only [logScaled,Nat.cast_add,add_div,Nat.cast_sum] at hmainder ⊢
    linarith only [H₂,C₂,hmainder]

def normalizedLogBounds : ℕ → ℕ → ℕ × ℕ := normalizedLogBoundsWithTerms 22

theorem normalizedLogBounds_sound (a b : ℕ) (hb : 0<b) (hba : b≤a) (hab : a≤2*b) :
    logScaled (normalizedLogBounds a b).1≤Real.log ((a:ℝ)/b) ∧
      Real.log ((a:ℝ)/b)≤logScaled (normalizedLogBounds a b).2 :=
  normalizedLogBoundsWithTerms_sound 22 a b hb hba hab


end HlawkaSchatten.Threshold
end

section

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

structure LogWitness where
  num : ℕ
  den : ℕ
  shift : ℤ

def LogWitness.rational (a : LogWitness) : ℚ := (a.num:ℚ)/a.den*(2:ℚ)^a.shift

def LogWitness.Valid (a : LogWitness) (x : ℚ) : Prop :=
  0<a.den ∧ a.den≤a.num ∧ a.num≤2*a.den ∧ x=a.rational

instance (a : LogWitness) (x : ℚ) : Decidable (a.Valid x) := by
  unfold LogWitness.Valid
  infer_instance

private def logTwoIntegerBounds : ℕ × ℕ :=
  (69314718055994530941721528616600,69314718055994530941797688462369)

private theorem exact_log_two_bounds : normalizedLogBounds 2 1=logTwoIntegerBounds := by
  decide +kernel

def LogWitness.bounds (a : LogWitness) : ℤ × ℤ :=
  let l := normalizedLogBounds a.num a.den
  let base := logTwoIntegerBounds
  if 0≤a.shift then
    (l.1+a.shift*base.1,l.2+a.shift*base.2)
  else (l.1+a.shift*base.2,l.2+a.shift*base.1)

private theorem LogWitness.real_eq {a : LogWitness} {x : ℚ} (ha : a.Valid x) :
    (x:ℝ)=(a.num:ℝ)/a.den*(2:ℝ)^a.shift := by
  rw [ha.2.2.2]
  simp [LogWitness.rational]

theorem LogWitness.real_pos {a : LogWitness} {x : ℚ} (ha : a.Valid x) : 0<(x:ℝ) := by
  rw [LogWitness.real_eq ha]
  have hn : 0<a.num := ha.1.trans_le ha.2.1
  have hn' : 0<(a.num:ℝ) := by exact_mod_cast hn
  have hd' : 0<(a.den:ℝ) := by exact_mod_cast ha.1
  exact mul_pos (div_pos hn' hd') (zpow_pos (by norm_num) _)

theorem LogWitness.sound {a : LogWitness} {x : ℚ} (ha : a.Valid x) :
    (a.bounds.1:ℝ)/logScale≤Real.log (x:ℝ) ∧
      Real.log (x:ℝ)≤(a.bounds.2:ℝ)/logScale := by
  have hb := normalizedLogBounds_sound a.num a.den ha.1 ha.2.1 ha.2.2.1
  have ht := normalizedLogBounds_sound 2 1 (by decide) (by decide) (by decide)
  rw [exact_log_two_bounds] at ht
  norm_num at ht
  have hn : (0:ℝ)<a.num := by exact_mod_cast (ha.1.trans_le ha.2.1)
  have hd : (0:ℝ)<a.den := by exact_mod_cast ha.1
  rw [LogWitness.real_eq ha,Real.log_mul (div_pos hn hd).ne' (zpow_pos (by norm_num : (0:ℝ)<2) _).ne',
    Real.log_zpow]
  by_cases h : 0≤a.shift
  · rw [LogWitness.bounds,if_pos h]
    push_cast
    simp only [add_div,mul_div_assoc]
    have hE : (0:ℝ)≤a.shift := by exact_mod_cast h
    exact ⟨add_le_add hb.1 (mul_le_mul_of_nonneg_left ht.1 hE),
      add_le_add hb.2 (mul_le_mul_of_nonneg_left ht.2 hE)⟩
  · rw [LogWitness.bounds,if_neg h]
    push_cast
    simp only [add_div,mul_div_assoc]
    have hE : (a.shift:ℝ)≤0 := by exact_mod_cast (le_of_not_ge h)
    exact ⟨add_le_add hb.1 (mul_le_mul_of_nonpos_left ht.2 hE),
      add_le_add hb.2 (mul_le_mul_of_nonpos_left ht.1 hE)⟩

private theorem scale_pos : (0:ℝ)<logScale := by norm_num [logScale]

theorem rational_rpow_upper {x y p : ℚ} (a b : LogWitness)
    (ha : a.Valid x) (hb : b.Valid y) (hp : 0≤p)
    (test : (p:ℚ)*(a.bounds.2:ℚ)≤(b.bounds.1:ℚ)) :
    (x:ℝ)^(p:ℝ)≤(y:ℝ) := by
  have hp' : (0:ℝ)≤p := by exact_mod_cast hp
  have htest : (p:ℝ)*(a.bounds.2:ℝ)≤(b.bounds.1:ℝ) := by exact_mod_cast test
  have hs := div_le_div_of_nonneg_right htest scale_pos.le
  rw [mul_div_assoc] at hs
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos (LogWitness.real_pos ha) _) (LogWitness.real_pos hb)).mp
  rw [Real.log_rpow (LogWitness.real_pos ha)]
  exact ((mul_le_mul_of_nonneg_left (LogWitness.sound ha).2 hp').trans hs).trans (LogWitness.sound hb).1

theorem rational_rpow_lower {x y p : ℚ} (a b : LogWitness)
    (ha : a.Valid x) (hb : b.Valid y) (hp : 0≤p)
    (test : (b.bounds.2:ℚ)≤(p:ℚ)*(a.bounds.1:ℚ)) :
    (y:ℝ)≤(x:ℝ)^(p:ℝ) := by
  have hp' : (0:ℝ)≤p := by exact_mod_cast hp
  have htest : (b.bounds.2:ℝ)≤(p:ℝ)*(a.bounds.1:ℝ) := by exact_mod_cast test
  have hs := div_le_div_of_nonneg_right htest scale_pos.le
  rw [mul_div_assoc] at hs
  apply (Real.log_le_log_iff (LogWitness.real_pos hb) (Real.rpow_pos_of_pos (LogWitness.real_pos ha) _)).mp
  rw [Real.log_rpow (LogWitness.real_pos ha)]
  exact ((LogWitness.sound hb).2.trans hs).trans (mul_le_mul_of_nonneg_left (LogWitness.sound ha).1 hp')


end HlawkaSchatten.Threshold
end

section

open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

structure RatInterval where
  lo : ℚ
  hi : ℚ

def RatInterval.Contains (I : RatInterval) (x : ℝ) : Prop := (I.lo:ℝ)≤x ∧ x≤(I.hi:ℝ)

def RatInterval.scale (b : ℚ) (I : RatInterval) : RatInterval :=
  if 0≤b then ⟨b*I.lo,b*I.hi⟩ else ⟨b*I.hi,b*I.lo⟩

def RatInterval.sum {ι : Type*} [Fintype ι] (F : ι → RatInterval) : RatInterval :=
  ⟨∑ i,(F i).lo,∑ i,(F i).hi⟩

def RatInterval.absUpper (I : RatInterval) : ℚ := max (-I.lo) I.hi

theorem RatInterval.contains_scale {x : ℝ} {I : RatInterval} (h : I.Contains x) (b : ℚ) :
    (I.scale b).Contains ((b:ℝ)*x) := by
  unfold RatInterval.Contains RatInterval.scale
  by_cases H : 0≤b
  · rw [if_pos H]
    have H' : (0:ℝ)≤b := by exact_mod_cast H
    simp only [Rat.cast_mul]
    exact ⟨mul_le_mul_of_nonneg_left h.1 H',mul_le_mul_of_nonneg_left h.2 H'⟩
  · rw [if_neg H]
    have H' : (b:ℝ)≤0 := by exact_mod_cast (le_of_not_ge H)
    simp only [Rat.cast_mul]
    exact ⟨mul_le_mul_of_nonpos_left h.2 H',mul_le_mul_of_nonpos_left h.1 H'⟩

theorem RatInterval.contains_sum {ι : Type*} [Fintype ι] {F : ι → RatInterval} {f : ι → ℝ}
    (h : ∀ i,(F i).Contains (f i)) : (RatInterval.sum F).Contains (∑ i,f i) := by
  unfold RatInterval.sum RatInterval.Contains
  simp only [Rat.cast_sum]
  exact ⟨Finset.sum_le_sum fun i _ => (h i).1,Finset.sum_le_sum fun i _ => (h i).2⟩

theorem RatInterval.abs_le_upper {x : ℝ} {I : RatInterval} (h : I.Contains x) :
    |x|≤(I.absUpper:ℝ) := by
  have h₁ : -I.lo≤I.absUpper := le_max_left _ _
  have h₂ : I.hi≤I.absUpper := le_max_right _ _
  have hL : -(I.lo:ℝ)≤(I.absUpper:ℝ) := by exact_mod_cast h₁
  have hR : (I.hi:ℝ)≤(I.absUpper:ℝ) := by exact_mod_cast h₂
  exact abs_le.mpr ⟨(neg_le_neg hL).trans_eq (neg_neg _)|>.trans h.1,h.2.trans hR⟩

end HlawkaSchatten.Threshold
end

section

open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

structure PowerIntervalCertificate where
  values : RatInterval
  argumentLog : LogWitness
  lowerLog : LogWitness
  upperLog : LogWitness

def lowerPowerExponent (x lo hi : ℚ) : ℚ := if x≤1 then hi else lo
def upperPowerExponent (x lo hi : ℚ) : ℚ := if x≤1 then lo else hi

def PowerIntervalCertificate.Valid (c : PowerIntervalCertificate) (x lo hi : ℚ) : Prop :=
  if x=0 then c.values.lo≤0 ∧ 0≤c.values.hi
  else c.argumentLog.Valid x ∧ c.upperLog.Valid c.values.hi ∧
    upperPowerExponent x lo hi*(c.argumentLog.bounds.2:ℚ)≤(c.upperLog.bounds.1:ℚ) ∧
    (c.values.lo≤0 ∨ c.lowerLog.Valid c.values.lo ∧
      (c.lowerLog.bounds.2:ℚ)≤lowerPowerExponent x lo hi*(c.argumentLog.bounds.1:ℚ))

instance (c : PowerIntervalCertificate) (x lo hi : ℚ) : Decidable (c.Valid x lo hi) := by
  unfold PowerIntervalCertificate.Valid
  split <;> infer_instance

theorem PowerIntervalCertificate.sound {c : PowerIntervalCertificate} {x lo hi : ℚ}
    (hc : c.Valid x lo hi) (hlo : 0<lo) {q : ℝ} (hl : (lo:ℝ)≤q) (hh : q≤(hi:ℝ)) :
    c.values.Contains ((x:ℝ)^q) := by
  have hLo : (0:ℝ)<lo := by exact_mod_cast hlo
  have hq := hLo.trans_le hl
  have hHi : (0:ℝ)<hi := hq.trans_le hh
  by_cases hzero : x=0
  · rw [PowerIntervalCertificate.Valid,if_pos hzero] at hc
    rw [hzero,Rat.cast_zero,Real.zero_rpow hq.ne']
    exact ⟨by exact_mod_cast hc.1,by exact_mod_cast hc.2⟩
  rw [PowerIntervalCertificate.Valid,if_neg hzero] at hc
  obtain ⟨ha,hb,hhigh,hlow⟩ := hc
  have hpos := LogWitness.real_pos ha
  have hplo : 0≤lowerPowerExponent x lo hi := by
    unfold lowerPowerExponent
    split
    · exact_mod_cast hHi.le
    · exact hlo.le
  have hphi : 0≤upperPowerExponent x lo hi := by
    unfold upperPowerExponent
    split
    · exact hlo.le
    · exact_mod_cast hHi.le
  have hleft : (x:ℝ)^((lowerPowerExponent x lo hi):ℝ)≤(x:ℝ)^q := by
    unfold lowerPowerExponent
    split
    · have h : (x:ℝ)≤1 := by exact_mod_cast ‹x≤1›
      exact Real.rpow_le_rpow_of_exponent_ge' hpos.le h hq.le hh
    · have h : (1:ℝ)≤x := by exact_mod_cast (le_of_not_ge ‹¬x≤1›)
      exact Real.rpow_le_rpow_of_exponent_le h hl
  have hright : (x:ℝ)^q≤(x:ℝ)^((upperPowerExponent x lo hi):ℝ) := by
    unfold upperPowerExponent
    split
    · have h : (x:ℝ)≤1 := by exact_mod_cast ‹x≤1›
      exact Real.rpow_le_rpow_of_exponent_ge' hpos.le h hLo.le hl
    · have h : (1:ℝ)≤x := by exact_mod_cast (le_of_not_ge ‹¬x≤1›)
      exact Real.rpow_le_rpow_of_exponent_le h hh
  refine ⟨?_,hright.trans (rational_rpow_upper _ _ ha hb hphi hhigh)⟩
  rcases hlow with h | ⟨h,test⟩
  · exact (show (c.values.lo:ℝ)≤0 by exact_mod_cast h).trans (Real.rpow_nonneg hpos.le _)
  · exact (rational_rpow_lower _ _ ha h hplo test).trans hleft


end HlawkaSchatten.Threshold
end

section

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def RatInterval.point (a : ℚ) : RatInterval := ⟨a,a⟩
def RatInterval.add (a b : RatInterval) : RatInterval := ⟨a.lo+b.lo,a.hi+b.hi⟩
def RatInterval.sub (a b : RatInterval) : RatInterval := ⟨a.lo-b.hi,a.hi-b.lo⟩
def RatInterval.mulNonneg (a b : RatInterval) : RatInterval := ⟨a.lo*b.lo,a.hi*b.hi⟩
def RatInterval.reciprocal (a : RatInterval) : RatInterval := ⟨1/a.hi,1/a.lo⟩

theorem RatInterval.point_contains (a : ℚ) : (RatInterval.point a).Contains (a:ℝ) :=
  ⟨le_rfl,le_rfl⟩

theorem RatInterval.contains_add {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.add b).Contains (x+y) := by
  simp only [RatInterval.add,RatInterval.Contains,Rat.cast_add]
  exact ⟨add_le_add ha.1 hb.1,add_le_add ha.2 hb.2⟩

theorem RatInterval.contains_sub {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.sub b).Contains (x-y) := by
  simp only [RatInterval.sub,RatInterval.Contains,Rat.cast_sub]
  exact ⟨sub_le_sub ha.1 hb.2,sub_le_sub ha.2 hb.1⟩

def RatInterval.maximum (a b : RatInterval) : RatInterval :=
  ⟨max a.lo b.lo,max a.hi b.hi⟩

theorem RatInterval.contains_maximum {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.maximum b).Contains (max x y) := by
  simp only [RatInterval.maximum,RatInterval.Contains,Rat.cast_max]
  exact ⟨max_le_max ha.1 hb.1,max_le_max ha.2 hb.2⟩

def RatInterval.absolute (a : RatInterval) : RatInterval :=
  ⟨max 0 (max a.lo (-a.hi)),a.absUpper⟩

theorem RatInterval.contains_absolute {a : RatInterval} {x : ℝ} (ha : a.Contains x) :
    a.absolute.Contains |x| := by
  refine ⟨?_,RatInterval.abs_le_upper ha⟩
  simp only [RatInterval.absolute,Rat.cast_max,Rat.cast_zero,Rat.cast_neg]
  exact max_le (abs_nonneg _) (max_le (ha.1.trans (le_abs_self _))
    ((neg_le_neg ha.2).trans (neg_le_abs _)))

theorem RatInterval.contains_mulNonneg {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) (h₁ : 0≤a.lo) (h₂ : 0≤b.lo) :
    (a.mulNonneg b).Contains (x*y) := by
  have h₁' : (0:ℝ)≤a.lo := by exact_mod_cast h₁
  have h₂' : (0:ℝ)≤b.lo := by exact_mod_cast h₂
  simp only [RatInterval.mulNonneg,RatInterval.Contains,Rat.cast_mul]
  exact ⟨mul_le_mul ha.1 hb.1 h₂' (h₁'.trans ha.1),
    mul_le_mul ha.2 hb.2 (h₂'.trans hb.1) (h₁'.trans (ha.1.trans ha.2))⟩

def RatInterval.mul (a b : RatInterval) : RatInterval :=
  let lower := b.scale a.lo
  let upper := b.scale a.hi
  ⟨min lower.lo upper.lo,max lower.hi upper.hi⟩

theorem RatInterval.contains_mul {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.mul b).Contains (x*y) := by
  have lo := RatInterval.contains_scale hb a.lo
  have hi := RatInterval.contains_scale hb a.hi
  simp only [RatInterval.mul,RatInterval.Contains,Rat.cast_min,Rat.cast_max] at ⊢
  rcases le_total 0 y with hy | hy
  · exact ⟨(min_le_left _ _).trans (lo.1.trans (mul_le_mul_of_nonneg_right ha.1 hy)),
      (mul_le_mul_of_nonneg_right ha.2 hy).trans (hi.2.trans (le_max_right _ _))⟩
  · exact ⟨(min_le_right _ _).trans (hi.1.trans (mul_le_mul_of_nonpos_right ha.2 hy)),
      (mul_le_mul_of_nonpos_right ha.1 hy).trans (lo.2.trans (le_max_left _ _))⟩

theorem RatInterval.contains_reciprocal {a : RatInterval} {x : ℝ}
    (ha : a.Contains x) (h₁ : 0<a.lo) : a.reciprocal.Contains (1/x) := by
  have h₁' : (0:ℝ)<a.lo := by exact_mod_cast h₁
  simp only [RatInterval.reciprocal,RatInterval.Contains,Rat.cast_div,Rat.cast_one]
  exact ⟨one_div_le_one_div_of_le (h₁'.trans_le ha.1) ha.2,one_div_le_one_div_of_le h₁' ha.1⟩

def RatInterval.divPos (a b : RatInterval) : RatInterval :=
  a.mul b.reciprocal

theorem RatInterval.contains_divPos {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) (hn : 0<b.lo) :
    (a.divPos b).Contains (x/y) := by
  simpa only [RatInterval.divPos,div_eq_mul_inv,one_mul] using
    RatInterval.contains_mul ha (RatInterval.contains_reciprocal hb hn)

theorem RatInterval.contains_divNonneg {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) (h₁ : 0≤a.lo) (h₂ : 0<b.lo)
    (h₃ : 0≤b.reciprocal.lo) : (a.mulNonneg b.reciprocal).Contains (x/y) := by
  simpa only [div_eq_mul_inv,one_mul] using
    RatInterval.contains_mulNonneg ha (RatInterval.contains_reciprocal hb h₂) h₁ h₃

theorem RatInterval.contains_of_endpoints {a b : RatInterval} {x : ℝ}
    (ha : a.Contains x) (h₁ : b.lo≤a.lo) (h₂ : a.hi≤b.hi) : b.Contains x := by
  exact ⟨(by exact_mod_cast h₁ : (b.lo:ℝ)≤a.lo).trans ha.1,
    ha.2.trans (by exact_mod_cast h₂)⟩

theorem RatInterval.contains_rpow_of_certificates {a exponent : RatInterval} {x q : ℝ}
    (ha : a.Contains x) (he : exponent.Contains q) (hX : 0≤a.lo) (hE : 0<exponent.lo)
    {left right : PowerIntervalCertificate}
    (hl : left.Valid a.lo exponent.lo exponent.hi) (hr : right.Valid a.hi exponent.lo exponent.hi) :
    (⟨left.values.lo,right.values.hi⟩ : RatInterval).Contains (x^q) := by
  have h0 : (0:ℝ)≤a.lo := by exact_mod_cast hX
  have h1 : (0:ℝ)<exponent.lo := by exact_mod_cast hE
  have hq : 0≤q := h1.le.trans he.1
  have hl' := PowerIntervalCertificate.sound hl hE he.1 he.2
  have hr' := PowerIntervalCertificate.sound hr hE he.1 he.2
  exact ⟨hl'.1.trans (Real.rpow_le_rpow h0 ha.1 hq),
    (Real.rpow_le_rpow (h0.trans ha.1) ha.2 hq).trans hr'.2⟩


end HlawkaSchatten.Threshold
end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MatrixCertificate
  HlawkaSchatten.HessianCertificate HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

def crossFirst : Fin 3 → Fin 3 := ![0,0,1]
def crossSecond : Fin 3 → Fin 3 := ![1,2,2]

noncomputable def crossGain (p : ℝ) (v : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  |v (crossFirst i)|^(p-2)*|v (crossSecond i)|^(p-2)/powerSum p v^(2-1/p)

theorem normHessian_crossGain {p : ℝ} {v : Fin 3 → ℝ} (hp : 2<p) (hv : v≠0)
    (z : Fin 3 → ℝ) : normHessian p v z=(p-1)*∑ i,
      crossGain p v i*(v (crossFirst i)*z (crossSecond i)-v (crossSecond i)*z (crossFirst i))^2 := by
  rw [normHessian_cross hp v z hv]
  congr 1
  simp only [crossGain,crossSum,crossSquare,Fin.sum_univ_three,
    show crossFirst 0=0 from rfl,show crossFirst 1=0 from rfl,show crossFirst 2=1 from rfl,
    show crossSecond 0=1 from rfl,show crossSecond 1=2 from rfl,show crossSecond 2=2 from rfl]
  ring

theorem crossGain_in_interval {p : ℝ} {v : Fin 3 → ℝ} (i : Fin 3)
    {weights : Fin 3 → RatInterval} {D : RatInterval}
    (hw : ∀ j,(weights j).Contains (|v j|^(p-2)))
    (hD : D.Contains (powerSum p v^(2-1/p)))
    (hw₀ : ∀ j,0≤(weights j).lo) (hD₀ : 0<D.lo) (hD₁ : 0≤D.reciprocal.lo) :
    (((weights (crossFirst i)).mulNonneg (weights (crossSecond i))).mulNonneg D.reciprocal).Contains
      (crossGain p v i) := by
  unfold crossGain
  apply RatInterval.contains_divNonneg
  · exact RatInterval.contains_mulNonneg (hw _) (hw _) (hw₀ _) (hw₀ _)
  · exact hD
  · exact mul_nonneg (hw₀ _) (hw₀ _)
  · exact hD₀
  · exact hD₁

def rankOne {n : ℕ} (c : ℚ) (f : Fin n → ℚ) (i j : Fin n) : ℚ := c*f i*f j

def crossMatrix {n : ℕ} (negative : Bool) (c₀ c₁ r₀ r₁ ε gain : ℚ)
    (f₀ f₁ : Fin n → ℚ) (i j : Fin n) : ℚ :=
  let phi (k : Fin n) := c₀*f₁ k-c₁*f₀ k
  let nominal := if negative then -gain*(1+ε) else gain*(1-ε)
  let error := if negative then -gain*(1+1/ε)*(r₀+r₁) else -gain*(1/ε-1)*(r₀+r₁)
  rankOne nominal phi i j + rankOne (error*r₀) f₁ i j + rankOne (error*r₁) f₀ i j

theorem quadratic_add {n : ℕ} (A B : Fin n → Fin n → ℝ) (x : Fin n → ℝ) :
    quadratic (fun i j => A i j+B i j) x=quadratic A x+quadratic B x := by
  simp only [quadratic,add_mul,Finset.sum_add_distrib]

theorem quadratic_rankOne {n : ℕ} (a : ℚ) (f : Fin n → ℚ) (x : Fin n → ℝ) :
    quadratic (fun i j => (rankOne a f i j : ℝ)) x=(a:ℝ)*(∑ i,(f i:ℝ)*x i)^2 := by
  simp only [rankOne,Rat.cast_mul]
  exact quadratic_rank_one (a:ℝ) _ x

theorem crossMatrix_eval {n : ℕ} (negative : Bool) (c₀ c₁ r₀ r₁ ε gain : ℚ)
    (f₀ f₁ : Fin n → ℚ) (x : Fin n → ℝ) :
    let z₀ := ∑ k,(f₀ k:ℝ)*x k
    let z₁ := ∑ k,(f₁ k:ℝ)*x k
    quadratic (fun i j => (crossMatrix negative c₀ c₁ r₀ r₁ ε gain f₀ f₁ i j:ℝ)) x =
      if negative then
        -(gain:ℝ)*((1+(ε:ℝ))*((c₀:ℝ)*z₁-(c₁:ℝ)*z₀)^2+
          (1+1/(ε:ℝ))*((r₀:ℝ)+(r₁:ℝ))*((r₀:ℝ)*z₁^2+(r₁:ℝ)*z₀^2))
      else
        (gain:ℝ)*((1-(ε:ℝ))*((c₀:ℝ)*z₁-(c₁:ℝ)*z₀)^2-
          (1/(ε:ℝ)-1)*((r₀:ℝ)+(r₁:ℝ))*((r₀:ℝ)*z₁^2+(r₁:ℝ)*z₀^2)) := by
  dsimp only
  have H : (∑ k, (↑(c₀*f₁ k-c₁*f₀ k):ℝ)*x k)=
      (c₀:ℝ)*(∑ k,(f₁ k:ℝ)*x k)-(c₁:ℝ)*(∑ k,(f₀ k:ℝ)*x k) := by
    simp only [Rat.cast_sub,Rat.cast_mul,sub_mul,Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc]
  simp only [Rat.cast_sub,Rat.cast_mul] at H
  cases negative <;> simp only [crossMatrix,Rat.cast_add,quadratic_add,quadratic_rankOne,H,
    Bool.false_eq_true,if_false,if_true,Rat.cast_mul,Rat.cast_div,Rat.cast_one,Rat.cast_sub,Rat.cast_neg] <;> ring

theorem crossMatrix_lower_bound {n : ℕ} {negative : Bool} {c₀ c₁ r₀ r₁ ε bound : ℚ}
    {v₀ v₁ gain : ℝ} (f₀ f₁ : Fin n → ℚ) (x : Fin n → ℝ)
    (h₀ : |v₀-c₀|≤r₀) (h₁ : |v₁-c₁|≤r₁) (hε : 0<ε) (hε₁ : ε≤1)
    (hgain : 0≤gain) (hbound : 0≤bound)
    (hg : if negative then gain≤bound else (bound:ℝ)≤gain) :
    quadratic (fun i j => (crossMatrix negative c₀ c₁ r₀ r₁ ε bound f₀ f₁ i j : ℝ)) x ≤
      (if negative then -gain else gain)*
        (v₀*(∑ k,(f₁ k:ℝ)*x k)-v₁*(∑ k,(f₀ k:ℝ)*x k))^2 := by
  have hε' : (0:ℝ)<ε := by exact_mod_cast hε
  have hε₁' : (ε:ℝ)≤1 := by exact_mod_cast hε₁
  have hb' : (0:ℝ)≤bound := by exact_mod_cast hbound
  rw [crossMatrix_eval]
  cases negative
  · exact cross_square_interval_lower h₀ h₁ hε' hε₁' hb' hg
  · simpa only [neg_mul,if_true] using neg_le_neg (cross_square_interval_upper h₀ h₁ hε' hgain hg
       (z₀:=∑ k,(f₀ k:ℝ)*x k) (z₁:=∑ k,(f₁ k:ℝ)*x k))


end HlawkaSchatten.MiddlePrimal
end

section

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def logWitnessFor (x : ℚ) : LogWitness :=
  if x.num≤0 then ⟨1,1,0⟩ else
    let a := x.num.natAbs
    let b := x.den
    let k := (a.log2:ℤ)-(b.log2:ℤ)
    let numerator := a <<< (-k).toNat
    let denominator := b <<< k.toNat
    if numerator<denominator then ⟨2*numerator,denominator,k-1⟩
    else ⟨numerator,denominator,k⟩

def packedPowerScale : ℕ := 10^13

def powerIntervalFromScaled (x : ℚ) (data : ℕ × ℕ) : PowerIntervalCertificate :=
  let lower := (data.1:ℚ)/packedPowerScale
  let upper := (data.2:ℚ)/packedPowerScale
  ⟨⟨lower,upper⟩,logWitnessFor x,logWitnessFor lower,logWitnessFor upper⟩


end HlawkaSchatten.Threshold
end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

structure EndpointPowers where
  lower : ℕ × ℕ
  upper : ℕ × ℕ

def EndpointPowers.range (e : EndpointPowers) (a : RatInterval) : RatInterval :=
  ⟨(powerIntervalFromScaled a.lo e.lower).values.lo,(powerIntervalFromScaled a.hi e.upper).values.hi⟩

def EndpointPowers.Valid (e : EndpointPowers) (a ex : RatInterval) : Prop :=
  0≤a.lo ∧ 0<ex.lo ∧ (powerIntervalFromScaled a.lo e.lower).Valid a.lo ex.lo ex.hi ∧
    (powerIntervalFromScaled a.hi e.upper).Valid a.hi ex.lo ex.hi

instance endpointPowersValidDecidable (e : EndpointPowers) (a ex : RatInterval) : Decidable (e.Valid a ex) := by
  unfold EndpointPowers.Valid
  infer_instance

theorem EndpointPowers.sound {e : EndpointPowers} {a ex : RatInterval} {x q : ℝ}
    (h : e.Valid a ex) (hx : a.Contains x) (hq : ex.Contains q) :
    (e.range a).Contains (x^q) :=
  RatInterval.contains_rpow_of_certificates hx hq h.1 h.2.1 h.2.2.1 h.2.2.2

structure BlockPowers where
  momentPowers : Fin 3 → EndpointPowers
  weightPowers : Fin 3 → EndpointPowers
  denominatorPower : EndpointPowers

def BlockPowers.momentRange (b : BlockPowers) (x : Fin 3 → RatInterval) (j : Fin 3) : RatInterval :=
  (b.momentPowers j).range (x j).absolute

def BlockPowers.weightRange (b : BlockPowers) (x : Fin 3 → RatInterval) (j : Fin 3) : RatInterval :=
  (b.weightPowers j).range (x j).absolute

def BlockPowers.massRange (b : BlockPowers) (x : Fin 3 → RatInterval) : RatInterval :=
  ((b.momentRange x 0).add (b.momentRange x 1)).add (b.momentRange x 2)

def BlockPowers.denominatorRange (b : BlockPowers) (x : Fin 3 → RatInterval) : RatInterval :=
  b.denominatorPower.range (b.massRange x)

def weightExponent (p : RatInterval) : RatInterval := p.sub (RatInterval.point 2)
def denExponent (p : RatInterval) : RatInterval := (RatInterval.point 2).sub p.reciprocal

def BlockPowers.Valid (b : BlockPowers) (x : Fin 3 → RatInterval) (p : RatInterval) : Prop :=
  (∀ j, (b.momentPowers j).Valid (x j).absolute p ∧
    (b.weightPowers j).Valid (x j).absolute (weightExponent p)) ∧
  b.denominatorPower.Valid (b.massRange x) (denExponent p) ∧
  0 < (b.denominatorRange x).lo ∧ 0 ≤ (b.denominatorRange x).reciprocal.lo

instance blockPowersValidDecidable (b : BlockPowers) (x : Fin 3 → RatInterval) (p : RatInterval) : Decidable (b.Valid x p) := by
  unfold BlockPowers.Valid
  infer_instance

theorem BlockPowers.weight_contains {b : BlockPowers} {x : Fin 3 → RatInterval} {P : RatInterval}
    {p : ℝ} {v : Fin 3 → ℝ} (hb : b.Valid x P) (hx : ∀ j,(x j).Contains (v j))
    (hp : P.Contains p) (j : Fin 3) : (b.weightRange x j).Contains (|v j|^(p-2)) := by
  apply EndpointPowers.sound (hb.1 j).2 (RatInterval.contains_absolute (hx j))
  exact RatInterval.contains_sub hp (RatInterval.point_contains 2)

theorem BlockPowers.denominator_contains {b : BlockPowers} {x : Fin 3 → RatInterval} {P : RatInterval}
    {p : ℝ} {v : Fin 3 → ℝ} (hb : b.Valid x P) (hx : ∀ j,(x j).Contains (v j))
    (hp : P.Contains p) (hP : 0<P.lo) : (b.denominatorRange x).Contains (powerSum p v^(2-1/p)) := by
  have H (j : Fin 3) : (b.momentRange x j).Contains (|v j|^p) :=
    EndpointPowers.sound (hb.1 j).1 (RatInterval.contains_absolute (hx j)) hp
  have hm : (b.massRange x).Contains (powerSum p v) := by
    simp only [powerSum,Fin.sum_univ_three]
    exact RatInterval.contains_add (RatInterval.contains_add (H 0) (H 1)) (H 2)
  exact EndpointPowers.sound hb.2.1 hm
    (RatInterval.contains_sub (RatInterval.point_contains 2) (RatInterval.contains_reciprocal hp hP))

def BlockPowers.gainRange (b : BlockPowers) (x : Fin 3 → RatInterval) (j : Fin 3) : RatInterval :=
  ((b.weightRange x (crossFirst j)).mulNonneg (b.weightRange x (crossSecond j))).mulNonneg
    (b.denominatorRange x).reciprocal

theorem BlockPowers.gain_contains {b : BlockPowers} {x : Fin 3 → RatInterval} {P : RatInterval}
    {p : ℝ} {v : Fin 3 → ℝ} (hb : b.Valid x P) (hx : ∀ j,(x j).Contains (v j))
    (hp : P.Contains p) (hP : 0<P.lo) (j : Fin 3) :
    (b.gainRange x j).Contains (crossGain p v j) := by
  apply crossGain_in_interval j (b.weight_contains hb hx hp) (b.denominator_contains hb hx hp hP)
  · intro i
    change 0≤((powerIntervalFromScaled (x i).absolute.lo (b.weightPowers i).lower).values.lo)
    change 0≤((b.weightPowers i).lower.1:ℚ)/packedPowerScale
    positivity
  · exact hb.2.2.1
  · exact hb.2.2.2

theorem BlockPowers.gain_lo_nonneg {b : BlockPowers} {x : Fin 3 → RatInterval} {P : RatInterval}
    (hb : b.Valid x P) (j : Fin 3) : 0≤(b.gainRange x j).lo := by
  have h (i : Fin 3) : 0≤(b.weightRange x i).lo := by
    change 0≤((b.weightPowers i).lower.1:ℚ)/packedPowerScale
    positivity
  exact mul_nonneg (mul_nonneg (h _) (h _)) hb.2.2.2


end HlawkaSchatten.MiddlePrimal
end

section

/- The cyclic-vector norm identities and permutation average are adapted from
   Ezzeri Esa, bwdaugherty and Yuxuan Xu's Apache-2.0 Hlawka-Schatten proofs. -/
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open Set
open scoped BigOperators

set_option autoImplicit false

namespace HlawkaSchatten.MiddlePrimal

/-- Permute both row and column indices of a triple. -/
def conjugate (e : Equiv.Perm (Fin 3)) (X : Triple) : Triple :=
  fun j i ↦ X (e j) (e i)

private def permutations : Fin 6 → Equiv.Perm (Fin 3) :=
  ![Equiv.refl _, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
    (Equiv.swap 0 1).trans (Equiv.swap 1 2), (Equiv.swap 1 2).trans (Equiv.swap 0 1)]

private theorem tripleDeficit_conjugate_six (p K : ℝ) (X : Triple) (k : Fin 6) :
    tripleDeficit p K (conjugate (permutations k) X) = tripleDeficit p K X := by
  have he (e : Equiv.Perm (Fin 3)) :
      tripleDeficit p K (conjugate e X) = hlawkaDeficit p K (X (e 0)) (X (e 1)) (X (e 2)) := by
    have hsum (u v : Fin 3 → ℝ) : u ∘ e + v ∘ e = (u + v) ∘ e := rfl
    change hlawkaDeficit p K (X (e 0) ∘ e) (X (e 1) ∘ e) (X (e 2) ∘ e) = _
    simp only [hlawkaDeficit, hsum, lpNorm_comp_equiv]
  rw [he]
  fin_cases k <;> simp [permutations, tripleDeficit, hlawkaDeficit, Equiv.swap_apply_def,
    add_comm, add_left_comm, add_assoc]

/-- The orbit average over the six simultaneous row-and-column permutations. -/
noncomputable def orbitAverage (X : Triple) : Triple :=
  ∑ k : Fin 6, (1 / 6 : ℝ) • conjugate (permutations k) X

/-- The average diagonal entry of a triple. -/
noncomputable def averageDiagonal (X : Triple) : ℝ := (X 0 0 + X 1 1 + X 2 2) / 3

/-- The average off-diagonal entry of a triple. -/
noncomputable def averageOffDiagonal (X : Triple) : ℝ :=
  (X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) / 6

/-- The orbit average is constant on diagonal and off-diagonal entries. -/
theorem orbitAverage_apply (X : Triple) (j i : Fin 3) :
    orbitAverage X j i = if i = j then averageDiagonal X else averageOffDiagonal X := by
  fin_cases j <;> fin_cases i <;>
    norm_num [orbitAverage, permutations, conjugate, Fin.sum_univ_succ, Equiv.swap_apply_def,
      averageDiagonal, averageOffDiagonal, Fin.ext_iff] <;> ring!

def ClosedCyclicBox (ell u v w : ℝ) (X : Triple) : Prop :=
  ∀ i j, if i=j then -u≤X i j ∧ X i j≤ -ell else v≤X i j ∧ X i j≤w

def TransverseDirection (Z : Triple) : Prop :=
  averageDiagonal Z=0 ∧ averageOffDiagonal Z=0

private theorem average_mem_box {ell u v w : ℝ} {X : Triple} (h : ClosedCyclicBox ell u v w X) :
    ClosedCyclicBox ell u v w (orbitAverage X) := by
  have d0 := h 0 0; have d1 := h 1 1; have d2 := h 2 2
  have a01 := h 0 1; have a02 := h 0 2; have a10 := h 1 0
  have a12 := h 1 2; have a20 := h 2 0; have a21 := h 2 1
  norm_num [Fin.ext_iff] at d0 d1 d2 a01 a02 a10 a12 a20 a21
  intro i j
  by_cases H : i=j
  · simp only [orbitAverage_apply,if_pos H,if_pos H.symm,averageDiagonal]
    constructor <;> linarith only [d0.1,d0.2,d1.1,d1.2,d2.1,d2.2]
  · simp only [orbitAverage_apply,if_neg H,if_neg (Ne.symm H),averageOffDiagonal]
    constructor <;> linarith only [a01.1,a02.1,a10.1,a12.1,a20.1,a21.1,
      a01.2,a02.2,a10.2,a12.2,a20.2,a21.2]

private theorem direction_from_average (X : Triple) : TransverseDirection (X-orbitAverage X) := by
  have off (i j : Fin 3) (h : j≠i) : orbitAverage X i j=averageOffDiagonal X := by
    rw [orbitAverage_apply,if_neg h]
  have diag (i : Fin 3) : orbitAverage X i i=averageDiagonal X := by
    rw [orbitAverage_apply,if_pos rfl]
  constructor
  · simp only [averageDiagonal,Pi.sub_apply,diag]; ring
  · simp only [averageOffDiagonal,Pi.sub_apply,off 0 1 (by decide),
      off 0 2 (by decide),off 1 0 (by decide),off 1 2 (by decide),off 2 0 (by decide),
      off 2 1 (by decide)]
    ring

private theorem box_nonzero {ell u v w : ℝ} (hEll : 0<ell) (hv : 0<v) (hu : u<2*v)
    {Y : Triple} (hY : ClosedCyclicBox ell u v w Y) :
    (∀ j,Y j≠0) ∧ totalTriple Y≠0 ∧ (∀ j,pairTriple Y j≠0) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    have H : -u≤Y i i ∧ Y i i≤ -ell := by
      simpa only [if_pos (show i=i from rfl),if_true] using hY i i
    have hi' : Y i i=0 := congrFun hi i
    linarith only [hi',H.2,hEll]
  · intro h
    have H := congrFun h 0
    have h0 := hY 0 0; have h1 := hY 1 0; have h2 := hY 2 0
    norm_num [Fin.ext_iff] at h0 h1 h2
    rw [HlawkaSchatten.DiagonalRealBundle.totalTriple_eq] at H
    change Y 0 0+Y 1 0+Y 2 0=0 at H
    linarith only [H,h0.1,h1.1,h2.1,hu]
  · intro i hi
    have H := congrFun hi i
    have h01 := hY 0 1; have h02 := hY 0 2; have h10 := hY 1 0
    have h12 := hY 1 2; have h20 := hY 2 0; have h21 := hY 2 1
    norm_num [Fin.ext_iff] at h01 h02 h10 h12 h20 h21
    fin_cases i
    · change Y 1 0+Y 2 0=0 at H; linarith only [H,h10.1,h20.1,hv]
    · change Y 0 1+Y 2 1=0 at H; linarith only [H,h01.1,h21.1,hv]
    · change Y 0 2+Y 1 2=0 at H; linarith only [H,h02.1,h12.1,hv]

private theorem box_line {ell u v w : ℝ} {Y X : Triple}
    (hY : ClosedCyclicBox ell u v w Y) (hX : ClosedCyclicBox ell u v w X)
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) : ClosedCyclicBox ell u v w (Y+t • (X-Y)) := by
  intro i j
  have HY := hY i j
  have HX := hX i j
  have comb : (Y+t • (X-Y)) i j=(1-t)*Y i j+t*X i j := by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]; ring
  rw [comb]
  have aux {b c : ℝ} (hy : b≤Y i j ∧ Y i j≤c) (hx : b≤X i j ∧ X i j≤c) :
      b≤(1-t)*Y i j+t*X i j ∧ (1-t)*Y i j+t*X i j≤c := by
    have h := sub_nonneg.mpr ht.2
    exact ⟨by linarith only [mul_le_mul_of_nonneg_left hy.1 h,mul_le_mul_of_nonneg_left hx.1 ht.1],
      by linarith only [mul_le_mul_of_nonneg_left hy.2 h,mul_le_mul_of_nonneg_left hx.2 ht.1]⟩
  split_ifs at HY HX ⊢ <;> exact aux HY HX

private theorem normSlope_add (p : ℝ) (v x y : Fin 3 → ℝ) :
    normSlope p v (x+y)=normSlope p v x+normSlope p v y := by
  simp only [normSlope,powerPair,Pi.add_apply,mul_add,Finset.sum_add_distrib]

private theorem normSlope_smul (p t : ℝ) (v x : Fin 3 → ℝ) :
    normSlope p v (t • x)=t*normSlope p v x := by
  unfold normSlope powerPair
  have H : (∑ i, |v i|^(p-2)*v i*(t • x) i)=t*(∑ i, |v i|^(p-2)*v i*x i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  rw [H]
  ring

private noncomputable def slopeLinear (p K : ℝ) (Y : Triple) : Triple →ₗ[ℝ] ℝ where
  toFun := deficitSlope p K Y
  map_add' Z W := by
    have pair : pairTriple (Z+W)=pairTriple Z+pairTriple W := by
      simpa only [one_smul] using HlawkaSchatten.DiagonalRealBundle.pairTriple_add_smul Z W 1
    have total : totalTriple (Z+W)=totalTriple Z+totalTriple W := by
      simpa only [one_smul] using HlawkaSchatten.DiagonalRealBundle.totalTriple_add_smul Z W 1
    simp only [deficitSlope,pair,total,Pi.add_apply,normSlope_add,Finset.sum_add_distrib]
    ring
  map_smul' t Z := by
    have pair : pairTriple (t • Z)=t • pairTriple Z := by
      ext i j
      fin_cases i <;> simp [pairTriple,mul_add]
    have total : totalTriple (t • Z)=t • totalTriple Z := by
      simp only [totalTriple,Pi.smul_apply,Finset.smul_sum]
    simp only [deficitSlope,pair,total,Pi.smul_apply,normSlope_smul,←Finset.mul_sum,
      RingHom.id_apply,smul_eq_mul]
    ring

private theorem stationary_average {p K ell u v w : ℝ} (hp : 1<p) (hEll : 0<ell)
    (hv : 0<v) (hu : u<2*v) {X Z : Triple} (hX : ClosedCyclicBox ell u v w X)
    (hZ : TransverseDirection Z) : deficitSlope p K (orbitAverage X) Z=0 := by
  let Y := orbitAverage X
  have hNon := box_nonzero hEll hv hu (average_mem_box hX)
  have derivative (W : Triple) : HasDerivAt (fun s : ℝ => tripleDeficit p K (Y+s • W))
      (deficitSlope p K Y W) 0 := by
    have H := HlawkaSchatten.DiagonalRealBundle.hasDerivAt_tripleDeficit_line hp K Y W 0
    simpa using H (by simpa using hNon.1) (by simpa using hNon.2.1) (by simpa using hNon.2.2)
  have hSym (k : Fin 6) : deficitSlope p K Y (conjugate (permutations k) Z)=deficitSlope p K Y Z := by
    let e := permutations k
    have hY : conjugate e Y=Y := by
      ext i j
      change orbitAverage X (e i) (e j)=orbitAverage X i j
      simp only [orbitAverage_apply,e.injective.eq_iff]
    have hF : (fun t : ℝ => tripleDeficit p K (Y+t • conjugate e Z))=
        (fun t : ℝ => tripleDeficit p K (Y+t • Z)) := by
      funext t
      have eq : conjugate e (Y+t • Z)=Y+t • conjugate e Z := by
        have R : conjugate e (Y+t • Z)=conjugate e Y+t • conjugate e Z := rfl
        simpa only [hY] using R
      rw [←eq]
      exact tripleDeficit_conjugate_six p K (Y+t • Z) k
    have H := derivative (conjugate e Z)
    rw [hF] at H
    exact H.unique (derivative Z)
  have hAvg : orbitAverage Z=0 := by
    ext i j
    rw [orbitAverage_apply,hZ.1,hZ.2]
    simp
  have hF (k : Fin 6) : slopeLinear p K Y (conjugate (permutations k) Z)=slopeLinear p K Y Z := hSym k
  have h := congrArg (slopeLinear p K Y) hAvg
  simp only [orbitAverage,map_sum,LinearMap.map_smul,hF,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,map_zero,nsmul_eq_mul,smul_eq_mul,Nat.cast_ofNat] at h
  change deficitSlope p K Y Z=0
  change 6*(1/6*deficitSlope p K Y Z)=0 at h
  linarith only [h]

/-- The deficit and its slope along the segment from the cyclic orbit average. -/
theorem orbit_line_derivatives {p K ell u v w : ℝ} (hp : 2<p)
    (hEll : 0<ell) (hv : 0<v) (hu : u<2*v)
    {X : Triple} (hX : ClosedCyclicBox ell u v w X) :
    let Y := orbitAverage X
    let Z := X-Y
    let f := fun t : ℝ ↦ tripleDeficit p K (Y+t • Z)
    let g := fun t : ℝ ↦ deficitSlope p K (Y+t • Z) Z
    f 0=tripleDeficit p K Y ∧ g 0=0 ∧ f 1=tripleDeficit p K X ∧
    ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (g t) t ∧
      HasDerivAt g (deficitHessian p K (Y+t • Z) Z) t := by
  dsimp only
  have hp1 : 1<p := by linarith only [hp]
  have hX' : orbitAverage X+(X-orbitAverage X)=X := by abel
  refine ⟨?_,?_,by simpa only [one_smul,hX'],?_⟩
  · simp only [zero_smul,add_zero]
  · simpa only [zero_smul,add_zero] using stationary_average (K:=K) hp1
      hEll hv hu hX (direction_from_average X)
  · intro t ht
    have htBox := box_line (average_mem_box hX) hX ht
    obtain ⟨a,b,c⟩ := box_nonzero hEll hv hu htBox
    exact ⟨HlawkaSchatten.DiagonalRealBundle.hasDerivAt_tripleDeficit_line
      hp1 K (orbitAverage X) (X-orbitAverage X) t a b c,
      HlawkaSchatten.DiagonalRealBundle.hasDerivAt_deficitSlope_line
      hp K (orbitAverage X) (X-orbitAverage X) t a b c⟩

theorem transverse_orbit_difference (X : Triple) : TransverseDirection (X-orbitAverage X) :=
  direction_from_average X

theorem orbit_line_mem_box {ell u v w : ℝ} {X : Triple} (hX : ClosedCyclicBox ell u v w X)
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) : ClosedCyclicBox ell u v w (orbitAverage X+t • (X-orbitAverage X)) :=
  box_line (average_mem_box hX) hX ht


end HlawkaSchatten.MiddlePrimal
end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

def transverseCoordinates (Z : Triple) : Fin 7 → ℝ :=
  ![Z 0 0,Z 1 1,Z 0 1,Z 0 2,Z 1 0,Z 1 2,Z 2 0]

private def entryForm (i j : Fin 3) (k : Fin 7) : ℚ :=
  let e (l : Fin 7) := if k.val=l.val then (1:ℚ) else 0
  let off := -e 2-e 3-e 4-e 5-e 6
  ![![e 0,e 2,e 3],![e 4,e 1,e 5],![e 6,off,-e 0-e 1]] i j

theorem transverse_entry_eq {Z : Triple} (hZ : TransverseDirection Z) (i j : Fin 3) :
    Z i j=∑ k,(entryForm i j k : ℝ)*transverseCoordinates Z k := by
  have hd := hZ.1
  have ho := hZ.2
  unfold averageDiagonal at hd
  unfold averageOffDiagonal at ho
  simp only [Fin.sum_univ_succ,Fin.sum_univ_one]
  fin_cases i <;> fin_cases j <;> norm_num [entryForm,transverseCoordinates,
    Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.vecHead,Matrix.vecTail,Matrix.head_cons,Matrix.tail_cons] <;>
    first | rfl | change Z 2 1 = _; linarith only [ho] | change Z 2 2 = _; linarith only [hd]

def blockRows (X : Triple) : Fin 7 → Fin 3 → ℝ :=
  ![X 0,X 1,X 0+X 1,X 2,X 0+X 2,X 1+X 2,totalTriple X]

def blockRowForm (r : Fin 7) (j : Fin 3) (k : Fin 7) : ℚ :=
   let a := entryForm 0 j k
   let b := entryForm 1 j k
   let c := entryForm 2 j k
   ![a,b,a+b,c,a+c,b+c,a+b+c] r

theorem transverse_block_eq {Z : Triple} (hZ : TransverseDirection Z) (r : Fin 7) (j : Fin 3) :
    blockRows Z r j=∑ k,(blockRowForm r j k : ℝ)*transverseCoordinates Z k := by
  have H (i : Fin 3) := transverse_entry_eq hZ i j
  fin_cases r <;> simp [blockRows,blockRowForm,Matrix.vecHead,Matrix.vecTail,
    HlawkaSchatten.DiagonalRealBundle.totalTriple_eq,Pi.add_apply,Rat.cast_add,add_mul,
    Finset.sum_add_distrib,←H]

theorem block_rows_not_zero {ell u v w : ℝ} (hEll : 0<ell) (hv : 0<v) (hu : u<2*v)
    {Y : Triple} (hY : ClosedCyclicBox ell u v w Y) (r : Fin 7) : blockRows Y r≠0 := by
  have d (i : Fin 3) : Y i i≤ -ell := by
    have H : -u≤Y i i ∧ Y i i≤ -ell := by simpa only [if_pos (show i=i from rfl),if_true] using hY i i
    exact H.2
  have off (i j : Fin 3) (hn : i≠j) : v≤Y i j := by
    have H : v≤Y i j ∧ Y i j≤w := by simpa only [if_neg hn] using hY i j
    exact H.1
  have diag : -u≤Y 0 0 := by
    have H : -u≤Y 0 0 ∧ Y 0 0≤ -ell := by simpa using hY 0 0
    exact H.1
  intro h
  have H (i : Fin 3) : blockRows Y r i=0 := congrFun h i
  fin_cases r
  · have m : Y 0 0=0 := H 0; linarith only [m,d 0,hEll]
  · have m : Y 1 1=0 := H 1; linarith only [m,d 1,hEll]
  · have m : Y 0 2+Y 1 2=0 := H 2; linarith only [m,off 0 2 (by decide),off 1 2 (by decide),hv]
  · have m : Y 2 2=0 := H 2; linarith only [m,d 2,hEll]
  · have m : Y 0 1+Y 2 1=0 := H 1; linarith only [m,off 0 1 (by decide),off 2 1 (by decide),hv]
  · have m : Y 1 0+Y 2 0=0 := H 0; linarith only [m,off 1 0 (by decide),off 2 0 (by decide),hv]
  · have m : totalTriple Y 0=0 := H 0
    rw [HlawkaSchatten.DiagonalRealBundle.totalTriple_eq] at m
    change Y 0 0+Y 1 0+Y 2 0=0 at m
    linarith only [m,diag,off 1 0 (by decide),off 2 0 (by decide),hu]

def signedBlockCoefficient (K : ℝ) : Fin 7 → ℝ :=
  ![2*K-1,2*K-1,-K,2*K-1,-K,-K,1]

theorem deficitHessian_eq_block_sum (p K : ℝ) (Y Z : Triple) :
    deficitHessian p K Y Z=∑ r,signedBlockCoefficient K r*normHessian p (blockRows Y r) (blockRows Z r) := by
  simp only [deficitHessian,Fin.sum_univ_succ,signedBlockCoefficient,blockRows,pairTriple,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  simp only [show (0:Fin 2).succ=(1:Fin 3) by decide,
    show (0:Fin 1).succ.succ=(2:Fin 3) by decide]
  try simp only [add_comm (Y 2) (Y 0),add_comm (Y 1) (Y 0),
    add_comm (Z 2) (Z 0),add_comm (Z 1) (Z 0)]
  ring


end HlawkaSchatten.MiddlePrimal
end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold HlawkaSchatten.MatrixCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

def blockIntervals (X : Fin 3 → Fin 3 → RatInterval) (r : Fin 7) (j : Fin 3) : RatInterval :=
  let a := X 0 j
  let b := X 1 j
  let c := X 2 j
  ![a,b,a.add b,c,a.add c,b.add c,(a.add b).add c] r

theorem blockIntervals_contains {X : Fin 3 → Fin 3 → RatInterval} {Y : Triple}
    (hX : ∀ i j,(X i j).Contains (Y i j)) (r : Fin 7) (j : Fin 3) :
    (blockIntervals X r j).Contains (blockRows Y r j) := by
  fin_cases r
  · exact hX _ _
  · exact hX _ _
  · exact RatInterval.contains_add (hX _ _) (hX _ _)
  · exact hX _ _
  · exact RatInterval.contains_add (hX _ _) (hX _ _)
  · exact RatInterval.contains_add (hX _ _) (hX _ _)
  · change (blockIntervals X 6 j).Contains (totalTriple Y j)
    rw [HlawkaSchatten.DiagonalRealBundle.totalTriple_eq]
    exact RatInterval.contains_add (RatInterval.contains_add (hX _ _) (hX _ _)) (hX _ _)

def negativeBlock (r : Fin 7) : Bool := decide (r=2 ∨ r=4 ∨ r=5)

noncomputable def blockGain (K : ℝ) (r : Fin 7) : ℝ :=
  if negativeBlock r then K else if r=6 then 1 else 2*K-1

def blockGainLit (K : RatInterval) (r : Fin 7) : RatInterval :=
  if negativeBlock r then K else if r=6 then RatInterval.point 1 else
    ⟨2*K.lo-1,2*K.hi-1⟩

theorem blockGain_positive {K : RatInterval} (hK : 1≤K.lo) (r : Fin 7) :
    0≤(blockGainLit K r).lo := by
  unfold blockGainLit
  split_ifs <;> change _ ≤ _ <;> norm_num [RatInterval.point] <;> linarith only [hK]

theorem blockGain_contains {L : RatInterval} {K : ℝ} (hK : L.Contains K) (r : Fin 7) :
    (blockGainLit L r).Contains (blockGain K r) := by
  unfold blockGainLit blockGain
  split_ifs
  · exact hK
  · simpa only [Rat.cast_one] using RatInterval.point_contains 1
  · change (↑(2*L.lo-1):ℝ)≤2*K-1 ∧ 2*K-1≤(↑(2*L.hi-1):ℝ)
    push_cast
    exact ⟨by linarith only [hK.1],by linarith only [hK.2]⟩

theorem signedBlockCoefficient_gain (K : ℝ) (r : Fin 7) :
    signedBlockCoefficient K r=if negativeBlock r then -blockGain K r else blockGain K r := by
  fin_cases r <;> rfl

def midpoint (r : RatInterval) : ℚ := (r.lo+r.hi)/2
def radius (r : RatInterval) : ℚ := (r.hi-r.lo)/2

theorem in_radius {r : RatInterval} {x : ℝ} (h : r.Contains x) : |x-midpoint r|≤radius r := by
  apply abs_le.mpr
  unfold midpoint radius
  push_cast
  exact ⟨by linarith only [h.1],by linarith only [h.2]⟩

structure TransverseCell where
  bounds : Fin 3 → Fin 3 → RatInterval
  powers : Fin 7 → BlockPowers
  eps : Fin 7 → Fin 3 → ℚ
  rounded : Fin 7 → Fin 7 → ℤ

structure TransverseBlockModel where
  bounds : Fin 7 → Fin 3 → RatInterval
  powers : Fin 7 → BlockPowers
  eps : Fin 7 → Fin 3 → ℚ

def TransverseCell.block (c : TransverseCell) (r : Fin 7) := blockIntervals c.bounds r

def TransverseCell.toBlocks (c : TransverseCell) : TransverseBlockModel := ⟨c.block,c.powers,c.eps⟩

def TransverseBlockModel.crossGainRange (c : TransverseBlockModel) (K : RatInterval) (r : Fin 7)
    (j : Fin 3) : RatInterval := (blockGainLit K r).mulNonneg ((c.powers r).gainRange (c.bounds r) j)

def TransverseBlockModel.rationalGain (c : TransverseBlockModel) (K : RatInterval) (r : Fin 7) (j : Fin 3) : ℚ :=
  let W := c.crossGainRange K r j
  if negativeBlock r then W.hi else W.lo

def TransverseBlockModel.part (c : TransverseBlockModel) (K : RatInterval) (r : Fin 7) (j : Fin 3) :
    Fin 7 → Fin 7 → ℚ :=
  let l := c.bounds r (crossFirst j)
  let h := c.bounds r (crossSecond j)
  crossMatrix (negativeBlock r) (midpoint l) (midpoint h) (radius l) (radius h)
    (c.eps r j) (c.rationalGain K r j) (blockRowForm r (crossFirst j)) (blockRowForm r (crossSecond j))

def TransverseBlockModel.matrix (c : TransverseBlockModel) (K : RatInterval) (i j : Fin 7) : ℚ :=
  ∑ r,∑ l,c.part K r l i j

abbrev TransverseCell.crossGainRange (c : TransverseCell) := c.toBlocks.crossGainRange
abbrev TransverseCell.rationalGain (c : TransverseCell) := c.toBlocks.rationalGain
abbrev TransverseCell.part (c : TransverseCell) := c.toBlocks.part
abbrev TransverseCell.matrix (c : TransverseCell) := c.toBlocks.matrix

def TransverseBlockModel.Valid (c : TransverseBlockModel) (P K : RatInterval) : Prop :=
  2<P.lo ∧ 1≤K.lo ∧ (∀ r,(c.powers r).Valid (c.bounds r) P) ∧
    (∀ r j,0<c.eps r j ∧ c.eps r j≤1)

instance transverseBlockModelValidDecidable (c : TransverseBlockModel) (P K : RatInterval) :
    Decidable (c.Valid P K) := by
  unfold TransverseBlockModel.Valid
  infer_instance

def transverseScale : ℚ := 10^10

def TransverseCell.Valid (c : TransverseCell) (P K : RatInterval) : Prop :=
  2<P.lo ∧ 1≤K.lo ∧
  (∀ r,(c.powers r).Valid (c.block r) P) ∧
  (∀ r j,0<c.eps r j ∧ c.eps r j≤1) ∧
  (∀ i j,c.rounded i j=c.rounded j i) ∧
  (∀ i j,|transverseScale*c.matrix K i j-(c.rounded i j:ℚ)|≤1) ∧
  check 7 (fun i j => c.rounded i j-(if i=j then (7:ℤ) else 0))=true

instance transverseCellValidDecidable (c : TransverseCell) (P K : RatInterval) : Decidable (c.Valid P K) := by
  unfold TransverseCell.Valid
  infer_instance

private theorem quadratic_sum {α : Type*} [Fintype α] {n : ℕ}
    (M : α → Fin n → Fin n → ℝ) (x : Fin n → ℝ) :
    quadratic (fun i j => ∑ r,M r i j) x=∑ r,quadratic (M r) x := by
  unfold quadratic
  simp only [Finset.sum_mul]
  calc
    _ = ∑ i,∑ r,∑ j,M r i j*x i*x j := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = _ := Finset.sum_comm

theorem TransverseBlockModel.lower_bound {c : TransverseBlockModel} {P K : RatInterval}
    (hc : c.Valid P K) {p k : ℝ} (hp : P.Contains p) (hk : K.Contains k)
    {Y : Triple} (hY : ∀ r j,(c.bounds r j).Contains (blockRows Y r j))
    (hne : ∀ r,blockRows Y r≠0) {Z : Triple} (hZ : TransverseDirection Z) :
    (p-1)*quadratic (fun i j => (c.matrix K i j:ℝ)) (transverseCoordinates Z)≤
      deficitHessian p k Y Z := by
  have hp₂ : (2:ℝ)<p := (by exact_mod_cast hc.1 : (2:ℝ)<P.lo).trans_le hp.1
  have hP₀ : 0<P.lo := (by norm_num : (0:ℚ)<2).trans hc.1
  let x := transverseCoordinates Z
  have E (r : Fin 7) (j : Fin 3) : quadratic (fun a b => (c.part K r j a b:ℝ)) x ≤
      signedBlockCoefficient k r * (crossGain p (blockRows Y r) j *
        (blockRows Y r (crossFirst j)*blockRows Z r (crossSecond j)-
          blockRows Y r (crossSecond j)*blockRows Z r (crossFirst j))^2) := by
    let v := blockRows Y r
    have hV (i : Fin 3) : (c.bounds r i).Contains (v i) := hY r i
    have hMag := blockGain_contains hk r
    have hMag₀ := blockGain_positive hc.2.1 r
    have hG := BlockPowers.gain_contains (b:=c.powers r) (hc.2.2.1 r) hV hp hP₀ j
    have hG₀ := BlockPowers.gain_lo_nonneg (hc.2.2.1 r) j
    have hW : (c.crossGainRange K r j).Contains (blockGain k r * crossGain p v j) :=
      RatInterval.contains_mulNonneg hMag hG hMag₀ hG₀
    have hW₀ : (0:ℚ) ≤ (c.crossGainRange K r j).lo := mul_nonneg hMag₀ hG₀
    have hWlo : (0:ℝ) ≤ (c.crossGainRange K r j).lo := by exact_mod_cast hW₀
    have hB₀ : 0≤c.rationalGain K r j := by
      unfold TransverseBlockModel.rationalGain
      split_ifs
      · have : (0:ℝ)≤(c.crossGainRange K r j).hi := hWlo.trans (hW.1.trans hW.2)
        exact_mod_cast this
      · exact hW₀
    have step := crossMatrix_lower_bound
      (negative:=negativeBlock r) (ε:=c.eps r j) (bound:=c.rationalGain K r j)
      (gain:=blockGain k r*crossGain p v j) (blockRowForm r (crossFirst j))
      (blockRowForm r (crossSecond j)) x (in_radius (hV (crossFirst j))) (in_radius (hV (crossSecond j)))
      (hc.2.2.2 r j).1 (hc.2.2.2 r j).2 (hWlo.trans hW.1) hB₀ (by
        unfold TransverseBlockModel.rationalGain
        split_ifs <;> [exact hW.2; exact hW.1])
    change quadratic (fun a b => (c.part K r j a b:ℝ)) x≤_ at step
    rw [← transverse_block_eq hZ r (crossFirst j),← transverse_block_eq hZ r (crossSecond j)] at step
    rw [signedBlockCoefficient_gain]
    change _ ≤ _ * (crossGain p v j * _)
    split_ifs with hn <;> simp only [hn,Bool.false_eq_true,if_true,if_false] at step <;>
      simpa only [v,neg_mul,mul_assoc] using step
  have hDef : deficitHessian p k Y Z=(p-1)*∑ r,∑ j,
      signedBlockCoefficient k r * (crossGain p (blockRows Y r) j *
        (blockRows Y r (crossFirst j)*blockRows Z r (crossSecond j)-
          blockRows Y r (crossSecond j)*blockRows Z r (crossFirst j))^2) := by
    rw [deficitHessian_eq_block_sum]
    have H (r : Fin 7) := normHessian_crossGain hp₂ (hne r) (blockRows Z r)
    simp only [H]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hMatrix : quadratic (fun i j => (c.matrix K i j:ℝ)) x=
      ∑ r,∑ j,quadratic (fun a b => (c.part K r j a b:ℝ)) x := by
    unfold TransverseBlockModel.matrix
    push_cast
    rw [quadratic_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [quadratic_sum]
  rw [hDef,hMatrix]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun j _ => E r j) (by linarith only [hp₂])

theorem TransverseCell.sound {c : TransverseCell} {P K : RatInterval}
    (hc : c.Valid P K) {p k : ℝ} (hp : P.Contains p) (hk : K.Contains k)
    {Y : Triple} (hY : ∀ i j,(c.bounds i j).Contains (Y i j))
    (hne : ∀ r,blockRows Y r≠0) {Z : Triple} (hZ : TransverseDirection Z) :
    0≤deficitHessian p k Y Z := by
  have hp₂ : (2:ℝ)<p := (by exact_mod_cast hc.1 : (2:ℝ)<P.lo).trans_le hp.1
  have hcoeff : c.toBlocks.Valid P K := ⟨hc.1,hc.2.1,hc.2.2.1,hc.2.2.2.1⟩
  have hLower := c.toBlocks.lower_bound hcoeff hp hk (blockIntervals_contains hY) hne hZ
  have hRounded := integer_padded_quadratic_nonneg (scale:=(transverseScale:ℝ))
    (M:=fun i j => (c.matrix K i j:ℝ)) (by norm_num [transverseScale]) c.rounded
    hc.2.2.2.2.1 (fun i j => by exact_mod_cast hc.2.2.2.2.2.1 i j) hc.2.2.2.2.2.2
      (transverseCoordinates Z)
  exact (mul_nonneg (by linarith only [hp₂]) hRounded).trans hLower


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 10000

def middleP : RatInterval := ⟨349/100,351/100⟩
def middleK : RatInterval := ⟨25389/20000,27/20⟩

abbrev MiddleBox (X : Triple) := ClosedCyclicBox (113/200) (131/200) (727/1000) (823/1000) X

def middleEntry (i j : Fin 3) : RatInterval :=
  if i=j then ⟨-131/200,-113/200⟩ else ⟨727/1000,823/1000⟩

def halfInterval (r : RatInterval) (b : Bool) : RatInterval :=
  if b then ⟨midpoint r,r.hi⟩ else ⟨r.lo,midpoint r⟩

def middleCellBounds (bits : Fin 3 → Fin 3 → Bool) (i j : Fin 3) : RatInterval :=
  halfInterval (middleEntry i j) (bits i j)

def decodedMiddleCell (code : Fin 512) (i j : Fin 3) : Bool :=
  code.val.testBit (8-(i.val*3+j.val))

end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalCutoff4
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 14000
set_option maxHeartbeats 20000000
set_option Elab.async false

def middleHessianRepresentative (i : Fin 104) : Fin 512 := Fin.ofNat _ (580581790142969355867696060617024666105321758836200633529120165279791740179083809650578022126274554095666769342602387262139343377268221138595379394381357582311415818216908602884791076542388845924142631391951380681319873752315493687641706464366195842148636532456400294734614676111872 >>> (9*i.val))

end HlawkaSchatten.MiddlePrimal
end

section

open Set
open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal

private noncomputable def weightPrimitive (t : ℝ) : ℝ := t - t^2/2

private theorem weighted_second_derivative_segment {f g h : ℝ → ℝ} {a b L : ℝ}
    (hab : a≤b) (hb : b≤1)
    (hDeriv : ∀ t ∈ Icc a b, HasDerivAt f (g t) t ∧ HasDerivAt g (h t) t)
    (hBound : ∀ t ∈ Icc a b, L≤h t) :
    L*(weightPrimitive b-weightPrimitive a) ≤
      (f b+(1-b)*g b)-(f a+(1-a)*g a) := by
  let F (t : ℝ) := f t+(1-t)*g t-L*weightPrimitive t
  have hF (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt F ((1-t)*(h t-L)) t := by
    have hi := hasDerivAt_id t
    have hW : HasDerivAt weightPrimitive (1-t) t := by
      apply (hi.sub ((hi.pow 2).div_const 2)).congr_deriv
      simp [id_eq]
    obtain ⟨hd₁,hd₂⟩ := hDeriv t ht
    apply ((hd₁.add ((hi.const_sub 1).mul hd₂)).sub (hW.const_mul L)).congr_deriv
    simp only [id_eq]
    ring
  have hMono : MonotoneOn F (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · exact fun t ht ↦ (hF t ht).continuousAt.continuousWithinAt
    · exact fun t ht ↦ (hF t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hT : t ∈ Icc a b := interior_subset ht
      rw [(hF t hT).deriv]
      exact mul_nonneg (sub_nonneg.mpr (hT.2.trans hb)) (sub_nonneg.mpr (hBound t hT))
  have h := hMono ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab
  dsimp only [F] at h
  linarith only [h]

/-- Integrate piecewise constant lower bounds on the second derivative with weight `1-t`. -/
theorem weighted_second_derivative_mesh {f g h : ℝ → ℝ} {n : ℕ} (knot L : ℕ → ℝ)
    (hStart : knot 0=0) (hEnd : knot n=1)
    (hMesh : ∀ i<n, 0≤knot i ∧ knot i≤knot (i+1) ∧ knot (i+1)≤1)
    (hDeriv : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (g t) t ∧ HasDerivAt g (h t) t)
    (hBound : ∀ i<n, ∀ t ∈ Icc (knot i) (knot (i+1)), L i≤h t) :
    (∑ i ∈ Finset.range n, L i*(weightPrimitive (knot (i+1))-weightPrimitive (knot i))) ≤
      f 1-f 0-g 0 := by
  let P (t : ℝ) := f t+(1-t)*g t
  have hSum := Finset.sum_le_sum (s:=Finset.range n) (fun i hi ↦ by
    have hi' := Finset.mem_range.mp hi
    have hM := hMesh i hi'
    exact weighted_second_derivative_segment hM.2.1 hM.2.2
      (fun t ht ↦ hDeriv t ⟨hM.1.trans ht.1,ht.2.trans hM.2.2⟩) (hBound i hi'))
  change _ ≤ (∑ i ∈ Finset.range n, (P (knot (i+1))-P (knot i))) at hSum
  rw [Finset.sum_range_sub (fun i ↦ P (knot i)),hStart,hEnd] at hSum
  dsimp only [P] at hSum
  linarith only [hSum]

/-- The exact weight of an equal subinterval of `[0,1]` in the Taylor bound. -/
noncomputable def uniformTaylorWeight (n i : ℕ) : ℝ := (2*((n:ℝ)-i)-1)/(2*(n:ℝ)^2)

theorem weighted_second_derivative_uniform {f g h : ℝ → ℝ} {n : ℕ} (hn : 0<n) (L : ℕ → ℝ)
    (hDeriv : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (g t) t ∧ HasDerivAt g (h t) t)
    (hBound : ∀ i<n, ∀ t ∈ Icc (i/(n:ℝ)) ((i+1:ℕ)/(n:ℝ)), L i≤h t) :
    (∑ i ∈ Finset.range n, L i*uniformTaylorWeight n i) ≤ f 1-f 0-g 0 := by
  have hN : 0<(n:ℝ) := by exact_mod_cast hn
  let knot (i : ℕ) : ℝ := i/(n:ℝ)
  have hMesh (i : ℕ) (hi : i<n) : 0≤knot i ∧ knot i≤knot (i+1) ∧ knot (i+1)≤1 := by
    refine ⟨by dsimp [knot]; positivity, ?_, (div_le_one hN).2 ?_⟩
    · exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i) hN.le
    · exact_mod_cast Nat.succ_le_of_lt hi
  have hSum := weighted_second_derivative_mesh knot L (by simp [knot])
    (by simp [knot,hN.ne']) hMesh hDeriv hBound
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) hSum
  intro i _
  congr 1
  unfold uniformTaylorWeight knot weightPrimitive
  push_cast
  field_simp
  ring

theorem weighted_second_derivative_uniform_fin {f g h : ℝ → ℝ} {n : ℕ} (hn : 0<n)
    (L : Fin n → ℝ)
    (hDeriv : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (g t) t ∧ HasDerivAt g (h t) t)
    (hBound : ∀ i : Fin n, ∀ t ∈ Icc (i.val/(n:ℝ)) ((i.val+1:ℕ)/(n:ℝ)), L i≤h t) :
    (∑ i : Fin n, L i*uniformTaylorWeight n i.val) ≤ f 1-f 0-g 0 := by
  let L' (i : ℕ) := if hi : i<n then L ⟨i,hi⟩ else 0
  have H := weighted_second_derivative_uniform hn L' hDeriv
    (fun i hi t ht ↦ by simpa only [L', dif_pos hi] using hBound ⟨i,hi⟩ t ht)
  rw [← Fin.sum_univ_eq_sum_range] at H
  simpa only [L', dif_pos (Fin.isLt _), Fin.eta] using H


end HlawkaSchatten.MiddlePrimal
end

section

open scoped BigOperators
open Set
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold HlawkaSchatten.MatrixCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

structure TransverseTaylorCell (n : ℕ) where
  path : Fin n → TransverseBlockModel
  rounded : Fin 7 → Fin 7 → ℤ

def TransverseTaylorCell.weightNumerator {n : ℕ} (i : Fin n) : ℚ := 2*((n:ℚ)-i.val)-1

def TransverseTaylorCell.matrix {n : ℕ} (c : TransverseTaylorCell n) (K : RatInterval)
    (a b : Fin 7) : ℚ :=
  ∑ i : Fin n, weightNumerator i * (c.path i).matrix K a b

def TransverseTaylorCell.Valid {n : ℕ} (c : TransverseTaylorCell n) (P K : RatInterval) : Prop :=
  (∀ i, (c.path i).Valid P K) ∧
  (∀ a b, c.rounded a b=c.rounded b a) ∧
  (∀ a b, |transverseScale*c.matrix K a b-(c.rounded a b:ℚ)|≤1) ∧
  check 7 (fun a b => c.rounded a b-(if a=b then (7:ℤ) else 0))=true

instance transverseTaylorCellValidDecidable {n : ℕ} (c : TransverseTaylorCell n) (P K : RatInterval) :
    Decidable (c.Valid P K) := by
  unfold TransverseTaylorCell.Valid
  infer_instance

private theorem quadratic_weighted_sum {n : ℕ} (w : Fin n → ℝ) (M : Fin n → Fin 7 → Fin 7 → ℝ)
    (x : Fin 7 → ℝ) :
    quadratic (fun a b ↦ ∑ i, w i * M i a b) x = ∑ i, w i * quadratic (M i) x := by
  unfold quadratic
  simp only [Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ a, ∑ i, ∑ b, (w i * M i a b) * x a * x b := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ = ∑ i, ∑ a, ∑ b, (w i * M i a b) * x a * x b := Finset.sum_comm
    _ = _ := by simp only [mul_assoc]

theorem TransverseTaylorCell.sound {n : ℕ} {c : TransverseTaylorCell n} {P K : RatInterval}
    (hn : 0<n) (hc : c.Valid P K) {p k ell u v w : ℝ} (hp : P.Contains p) (hk : K.Contains k)
    (hp₂ : 2<p) (hell : 0<ell) (hv : 0<v) (hu : u<2*v)
    {X : Triple} (hX : ClosedCyclicBox ell u v w X)
    (hne : ∀ t ∈ Icc (0:ℝ) 1, ∀ r,
      blockRows (orbitAverage X+t • (X-orbitAverage X)) r≠0)
    (hPath : ∀ i : Fin n, ∀ t ∈ Icc (i.val/(n:ℝ)) ((i.val+1:ℕ)/(n:ℝ)), ∀ r j,
      ((c.path i).bounds r j).Contains (blockRows (orbitAverage X+t • (X-orbitAverage X)) r j)) :
    tripleDeficit p k (orbitAverage X)≤tripleDeficit p k X := by
  let Z := X-orbitAverage X
  let x := transverseCoordinates Z
  let L (i : Fin n) := (p-1)*quadratic (fun a b ↦ ((c.path i).matrix K a b:ℝ)) x
  have hQ : 0≤quadratic (fun a b ↦ (c.matrix K a b:ℝ)) x :=
    integer_padded_quadratic_nonneg (scale:=(transverseScale:ℝ))
      (M:=fun a b ↦ (c.matrix K a b:ℝ)) (by norm_num [transverseScale]) c.rounded
      hc.2.1 (fun a b ↦ by exact_mod_cast hc.2.2.1 a b) hc.2.2.2 x
  have hMatrix : quadratic (fun a b ↦ (c.matrix K a b:ℝ)) x =
      ∑ i, (weightNumerator i:ℝ)*quadratic (fun a b ↦ ((c.path i).matrix K a b:ℝ)) x := by
    unfold TransverseTaylorCell.matrix
    push_cast
    exact quadratic_weighted_sum _ _ x
  have hN : (0:ℝ)<n := by exact_mod_cast hn
  have hWeighted : 0≤∑ i : Fin n, L i*uniformTaylorWeight n i.val := by
    have he : (∑ i : Fin n, L i*uniformTaylorWeight n i.val) =
        ((p-1)/(2*(n:ℝ)^2))*quadratic (fun a b ↦ (c.matrix K a b:ℝ)) x := by
      rw [hMatrix,Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      unfold L uniformTaylorWeight TransverseTaylorCell.weightNumerator
      push_cast
      ring
    rw [he]
    exact mul_nonneg (div_nonneg (by linarith only [hp₂]) (by positivity)) hQ
  have hD := orbit_line_derivatives (K:=k) hp₂ hell hv hu hX
  dsimp only at hD
  have hBound (i : Fin n) (t : ℝ) (ht : t ∈ Icc (i.val/(n:ℝ)) ((i.val+1:ℕ)/(n:ℝ))) :
      L i ≤ deficitHessian p k (orbitAverage X+t • Z) Z := by
    have ht₀ : (0:ℝ)≤(i.val:ℝ)/n := by positivity
    have ht₁ : ((i.val+1:ℕ):ℝ)/n≤1 := (div_le_one hN).2 (by exact_mod_cast Nat.succ_le_of_lt i.isLt)
    exact (c.path i).lower_bound (hc.1 i) hp hk (hPath i t ht)
      (hne t ⟨ht₀.trans ht.1,ht.2.trans ht₁⟩) (transverse_orbit_difference X)
  have H := hWeighted.trans (weighted_second_derivative_uniform_fin hn L hD.2.2.2 hBound)
  rw [hD.1,hD.2.1,hD.2.2.1,sub_zero] at H
  exact sub_nonneg.mp H

end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

def seamTransverseEntry (ell u v w : ℚ) (i j : Fin 3) : RatInterval :=
  if i=j then ⟨-u,-ell⟩ else ⟨v,w⟩

def seamTransverseGridCell (ell u v w : ℚ) (code : Fin 512) (i j : Fin 3) : RatInterval :=
  halfInterval (seamTransverseEntry ell u v w i j) (decodedMiddleCell code i j)

def SeamIntegratedGrowthOn (ell u v w : ℚ) (P M : RatInterval) (K : Fin 2 → RatInterval)
    (B : Fin 3 → Fin 3 → RatInterval) : Prop :=
  ∀ {p : ℝ}, P.Contains p → ∀ {Y : Triple},
    (∀ i j,(B i j).Contains (Y i j)) → M.Contains (averageOffDiagonal Y) →
    ClosedCyclicBox ell u v w Y → ∀ (j : Fin 2),
      tripleDeficit p (K j).lo (orbitAverage Y)≤tripleDeficit p (K j).lo Y

def SeamIntegratedDiagGrowthOn (ell u v w : ℚ) (P M D : RatInterval) (K : Fin 2 → RatInterval)
    (B : Fin 3 → Fin 3 → RatInterval) : Prop :=
  ∀ {p : ℝ}, P.Contains p → ∀ {Y : Triple},
    (∀ i j,(B i j).Contains (Y i j)) → M.Contains (averageOffDiagonal Y) →
    D.Contains (averageDiagonal Y) → ClosedCyclicBox ell u v w Y → ∀ (j : Fin 2),
      tripleDeficit p (K j).lo (orbitAverage Y)≤tripleDeficit p (K j).lo Y

end HlawkaSchatten.MiddlePrimal
end

section

open scoped BigOperators
open Set
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold HlawkaSchatten.MatrixCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

def seamTransverseGram (i j : Fin 7) : ℤ :=
  (if i.val=j.val then 1 else 0) + (if i.val<2 ↔ j.val<2 then 1 else 0)

def seamTransverseSquares (Z : Triple) : ℝ := ∑ i, ∑ j, (Z i j)^2

theorem seamTransverseGram_eq {Z : Triple} (hZ : TransverseDirection Z) :
    quadratic (fun i j ↦ (seamTransverseGram i j:ℝ)) (transverseCoordinates Z) =
      seamTransverseSquares Z := by
  have hd := hZ.1
  have ho := hZ.2
  unfold averageDiagonal at hd
  unfold averageOffDiagonal at ho
  have hdiag : Z 2 2 = -Z 0 0-Z 1 1 := by linarith only [hd]
  have hoff : Z 2 1 = -Z 0 1-Z 0 2-Z 1 0-Z 1 2-Z 2 0 := by linarith only [ho]
  norm_num [quadratic,seamTransverseGram,seamTransverseSquares,transverseCoordinates,
    Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.vecHead,Matrix.vecTail]
  rw [hdiag,hoff]
  ring

def TransverseTaylorCell.ShiftValid {n : ℕ} (c : TransverseTaylorCell n)
    (P K : RatInterval) (g : ℤ) : Prop :=
  (∀ i, (c.path i).Valid P K) ∧ 0≤g ∧
  (∀ a b, c.rounded a b=c.rounded b a) ∧
  (∀ a b, |transverseScale*c.matrix K a b-(c.rounded a b:ℚ)|≤1) ∧
  check 7 (fun a b => c.rounded a b+g*seamTransverseGram a b-(if a=b then (7:ℤ) else 0))=true

instance transverseTaylorCellShiftValidDecidable {n : ℕ} (c : TransverseTaylorCell n)
    (P K : RatInterval) (g : ℤ) : Decidable (c.ShiftValid P K g) := by
  unfold TransverseTaylorCell.ShiftValid
  infer_instance

private theorem seam_weighted_quadratic {n : ℕ} (w : Fin n → ℝ)
    (M : Fin n → Fin 7 → Fin 7 → ℝ) (x : Fin 7 → ℝ) :
    quadratic (fun a b ↦ ∑ i, w i * M i a b) x = ∑ i, w i * quadratic (M i) x := by
  unfold quadratic
  simp only [Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ a, ∑ i, ∑ b, (w i * M i a b) * x a * x b := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ = ∑ i, ∑ a, ∑ b, (w i * M i a b) * x a * x b := Finset.sum_comm
    _ = _ := by simp only [mul_assoc]

theorem TransverseTaylorCell.sound_shifted {n : ℕ} {c : TransverseTaylorCell n}
    {P K : RatInterval} {g : ℤ} (hn : 0<n) (hc : c.ShiftValid P K g)
    {p k ell u v w budget V : ℝ} (hp : P.Contains p) (hk : K.Contains k)
    (hp₂ : 2<p) (hell : 0<ell) (hv : 0<v) (hu : u<2*v)
    {X : Triple} (hX : ClosedCyclicBox ell u v w X)
    (hV : seamTransverseSquares (X-orbitAverage X) ≤ V)
    (hCost : ((P.hi:ℝ)-1)*(g:ℝ)*V ≤ budget*(2*(n:ℝ)^2*(transverseScale:ℝ)))
    (hne : ∀ t ∈ Icc (0:ℝ) 1, ∀ r,
      blockRows (orbitAverage X+t • (X-orbitAverage X)) r≠0)
    (hPath : ∀ i : Fin n, ∀ t ∈ Icc (i.val/(n:ℝ)) ((i.val+1:ℕ)/(n:ℝ)), ∀ r j,
      ((c.path i).bounds r j).Contains (blockRows (orbitAverage X+t • (X-orbitAverage X)) r j)) :
    tripleDeficit p k (orbitAverage X)-budget ≤ tripleDeficit p k X := by
  let Z := X-orbitAverage X
  let x := transverseCoordinates Z
  let S := (transverseScale:ℝ)
  let A (i j : Fin 7) : ℤ := c.rounded i j+g*seamTransverseGram i j
  let M (i j : Fin 7) : ℝ := (c.matrix K i j:ℝ)
  let G (i j : Fin 7) : ℝ := (seamTransverseGram i j:ℝ)
  let L (i : Fin n) := (p-1)*quadratic (fun a b ↦ ((c.path i).matrix K a b:ℝ)) x
  have hSym (i j) : A i j=A j i := by
    simp only [A,hc.2.2.1 i j]
    have h : seamTransverseGram i j = seamTransverseGram j i := by
      simp only [seamTransverseGram,eq_comm,iff_comm]
    rw [h]
  have hRound (i j) : |1*(S*M i j+(g:ℝ)*G i j)-(A i j:ℝ)|≤1 := by
    simp only [one_mul,A,G,Int.cast_add,Int.cast_mul,add_sub_add_right_eq_sub]
    have H : |S*M i j-(c.rounded i j:ℝ)|≤1 := by
      dsimp [S,M]
      exact_mod_cast hc.2.2.2.1 i j
    exact H
  have hQ := integer_padded_quadratic_nonneg (scale:=(1:ℝ)) (by norm_num)
    (fun i j ↦ S*M i j+(g:ℝ)*G i j) A hSym hRound hc.2.2.2.2 x
  have hForm : quadratic (fun i j ↦ S*M i j+(g:ℝ)*G i j) x =
      S*quadratic M x+(g:ℝ)*quadratic G x := by
    simp only [quadratic,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
  have hGram : quadratic G x = seamTransverseSquares Z :=
    seamTransverseGram_eq (transverse_orbit_difference X)
  rw [hForm,hGram] at hQ
  have hQ' : -((g:ℝ)*seamTransverseSquares Z) ≤ S*quadratic M x := by linarith only [hQ]
  have hNonneg : (0:ℝ)≤g := by exact_mod_cast hc.2.1
  have hSquares0 : 0≤seamTransverseSquares Z :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hV0 : 0≤V := hSquares0.trans hV
  have hLoss : (p-1)*((g:ℝ)*seamTransverseSquares Z) ≤ budget*(2*(n:ℝ)^2*S) := by
    have hpp : p-1≤(P.hi:ℝ)-1 := sub_le_sub_right hp.2 1
    calc
      _ ≤ (p-1)*((g:ℝ)*V) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hV hNonneg) (by linarith only [hp₂])
      _ ≤ ((P.hi:ℝ)-1)*((g:ℝ)*V) := mul_le_mul_of_nonneg_right hpp (mul_nonneg hNonneg hV0)
      _ ≤ _ := by simpa only [S,mul_assoc] using hCost
  have hMatrix : quadratic M x =
      ∑ i, (TransverseTaylorCell.weightNumerator i:ℝ)*
        quadratic (fun a b ↦ ((c.path i).matrix K a b:ℝ)) x := by
    dsimp [M,TransverseTaylorCell.matrix]
    push_cast
    exact seam_weighted_quadratic _ _ x
  have hN : (0:ℝ)<n := by exact_mod_cast hn
  have hS : 0<S := by norm_num [S,transverseScale]
  have hWeightedEq : (∑ i : Fin n, L i*uniformTaylorWeight n i.val) =
      (p-1)/(2*(n:ℝ)^2)*quadratic M x := by
    rw [hMatrix,Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    unfold L uniformTaylorWeight TransverseTaylorCell.weightNumerator
    push_cast
    ring
  have hWeighted : -budget≤∑ i : Fin n, L i*uniformTaylorWeight n i.val := by
    rw [hWeightedEq,show (p-1)/(2*(n:ℝ)^2)*quadratic M x =
      ((p-1)*(S*quadratic M x))/(2*(n:ℝ)^2*S) by field_simp [hN.ne',hS.ne']]
    apply (le_div_iff₀ (by positivity)).2
    have H := mul_le_mul_of_nonneg_left hQ' (show 0≤p-1 by linarith only [hp₂])
    linarith only [hLoss,H]
  have hD := orbit_line_derivatives (K:=k) hp₂ hell hv hu hX
  dsimp only at hD
  have hBound (i : Fin n) (t : ℝ) (ht : t ∈ Icc (i.val/(n:ℝ)) ((i.val+1:ℕ)/(n:ℝ))) :
      L i ≤ deficitHessian p k (orbitAverage X+t • Z) Z := by
    have ht₀ : (0:ℝ)≤(i.val:ℝ)/n := by positivity
    have ht₁ : ((i.val+1:ℕ):ℝ)/n≤1 := (div_le_one hN).2 (by exact_mod_cast Nat.succ_le_of_lt i.isLt)
    exact (c.path i).lower_bound (hc.1 i) hp hk (hPath i t ht)
      (hne t ⟨ht₀.trans ht.1,ht.2.trans ht₁⟩) (transverse_orbit_difference X)
  have H := hWeighted.trans (weighted_second_derivative_uniform_fin hn L hD.2.2.2 hBound)
  rw [hD.1,hD.2.1,hD.2.2.1,sub_zero] at H
  linarith only [H]

theorem seam_cyclic_deficit_nonneg_of_slack {p lo hi budget : ℝ} {X : Triple}
    (hlo : lo≤cyclicConstant p) (hhi : cyclicConstant p≤hi)
    (hAvg : budget≤tripleDeficit p (cyclicConstant p) (orbitAverage X))
    (hL : tripleDeficit p lo (orbitAverage X)-budget≤tripleDeficit p lo X)
    (hU : tripleDeficit p hi (orbitAverage X)-budget≤tripleDeficit p hi X) :
    0≤tripleDeficit p (cyclicConstant p) X := by
  let K := cyclicConstant p
  let gap (k : ℝ) := tripleDeficit p k X-tripleDeficit p k (orbitAverage X)+budget
  have hL' : 0≤gap lo := by unfold gap; linarith only [hL]
  have hU' : 0≤gap hi := by unfold gap; linarith only [hU]
  have H : 0≤gap K := by
    rcases lt_or_eq_of_le (hlo.trans hhi) with h | h
    · have hMix : (hi-lo)*gap K=(hi-K)*gap lo+(K-lo)*gap hi := by
        unfold gap tripleDeficit hlawkaDeficit
        ring
      have hG : 0≤(hi-lo)*gap K := by
        rw [hMix]
        exact add_nonneg (mul_nonneg (sub_nonneg.mpr hhi) hL') (mul_nonneg (sub_nonneg.mpr hlo) hU')
      exact nonneg_of_mul_nonneg_right hG (sub_pos.mpr h)
    · have he : K=lo := le_antisymm (hhi.trans h.ge) hlo
      rwa [he]
  unfold gap at H
  exact le_trans (sub_nonneg.mpr hAvg) (by linarith only [H])

private theorem seam_variance_le {n : ℕ} (z : Fin n → ℝ) {μ a b : ℝ}
    (hsum : ∑ i, z i = (n:ℝ)*μ) (hz : ∀ i, a≤z i ∧ z i≤b) :
    (∑ i,(z i-μ)^2)≤(n:ℝ)*(b-a)^2/4 := by
  let mid := (a+b)/2
  have hzero : ∑ i, (z i-μ) = 0 := by
    simp [Finset.sum_sub_distrib,hsum,nsmul_eq_mul]
  have hpoint (i : Fin n) : (z i-mid)^2 = (z i-μ)^2+2*(μ-mid)*(z i-μ)+(μ-mid)^2 := by ring
  have hsumMid : (∑ i,(z i-mid)^2) = (∑ i,(z i-μ)^2)+(n:ℝ)*(μ-mid)^2 := by
    simp only [hpoint,Finset.sum_add_distrib,←Finset.mul_sum,hzero,mul_zero,add_zero,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hmax (i : Fin n) : (z i-mid)^2 ≤ (b-a)^2/4 := by
    dsimp [mid]
    nlinarith only [mul_nonneg (sub_nonneg.mpr (hz i).1) (sub_nonneg.mpr (hz i).2)]
  have htotal := Finset.sum_le_sum (s:=Finset.univ) (fun i _ ↦ hmax i)
  rw [hsumMid] at htotal
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at htotal
  nlinarith only [htotal,mul_nonneg (Nat.cast_nonneg n) (sq_nonneg (μ-mid))]

theorem seamTransverseSquares_le_box {ell u v w : ℝ} {X : Triple}
    (hX : ClosedCyclicBox ell u v w X) :
    seamTransverseSquares (X-orbitAverage X) ≤ (3*(u-ell)^2+6*(w-v)^2)/4 := by
  let d (i : Fin 3) := X i i
  let o : Fin 6 → ℝ := ![X 0 1,X 0 2,X 1 0,X 1 2,X 2 0,X 2 1]
  have hdsum : ∑ i, d i = (3:ℝ)*averageDiagonal X := by
    simp [d,averageDiagonal,Fin.sum_univ_succ]
    ring
  have hosum : ∑ i, o i = (6:ℝ)*averageOffDiagonal X := by
    simp [o,averageOffDiagonal,Fin.sum_univ_succ]
    ring
  have hd (i : Fin 3) : -u≤d i ∧ d i≤ -ell := by simpa [d] using hX i i
  have ho (i : Fin 6) : v≤o i ∧ o i≤w := by
    fin_cases i
    · simpa [o] using hX 0 1
    · simpa [o] using hX 0 2
    · simpa [o] using hX 1 0
    · simpa [o] using hX 1 2
    · simpa [o] using hX 2 0
    · simpa [o] using hX 2 1
  have hdVar := seam_variance_le d hdsum hd
  have hoVar := seam_variance_le o hosum ho
  have hSquares : seamTransverseSquares (X-orbitAverage X) =
      (∑ i, (d i-averageDiagonal X)^2)+(∑ i, (o i-averageOffDiagonal X)^2) := by
    simp [seamTransverseSquares,Pi.sub_apply,orbitAverage_apply,Fin.sum_univ_succ,d,o]
    ring
  rw [hSquares]
  nlinarith only [hdVar,hoVar]


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.Threshold HlawkaSchatten.MatrixCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

def SeamIntegratedDiagSlackOn (ell u v w : ℚ) (P M D K : RatInterval) (budget : ℝ)
    (B : Fin 3 → Fin 3 → RatInterval) : Prop :=
  ∀ {p k : ℝ}, P.Contains p → K.Contains k → ∀ {Y : Triple},
    (∀ i j,(B i j).Contains (Y i j)) → M.Contains (averageOffDiagonal Y) →
    D.Contains (averageDiagonal Y) → ClosedCyclicBox ell u v w Y →
    tripleDeficit p k (orbitAverage Y)-budget≤tripleDeficit p k Y

private theorem seamTaylorMatrix_swap {n : ℕ} (c : TransverseTaylorCell n)
    (K : RatInterval) (a b : Fin 7) : c.matrix K a b=c.matrix K b a := by
  unfold TransverseTaylorCell.matrix
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  unfold TransverseBlockModel.matrix
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro l _
  unfold TransverseBlockModel.part crossMatrix rankOne
  ring

theorem TransverseTaylorCell.shiftValid_of_upper_rounding {n : ℕ} {c : TransverseTaylorCell n}
    {P K : RatInterval} {g : ℤ} (hPath : ∀ i, (c.path i).Valid P K) (hg : 0≤g)
    (hSymm : ∀ a b,c.rounded a b=c.rounded b a)
    (hRound : ∀ a b,a≤b → |transverseScale*c.matrix K a b-(c.rounded a b:ℚ)|≤1)
    (hCheck : check 7 (fun a b => c.rounded a b+g*seamTransverseGram a b-
      (if a=b then (7:ℤ) else 0))=true) : c.ShiftValid P K g := by
  refine ⟨hPath,hg,hSymm,?_,hCheck⟩
  intro a b
  rcases le_total a b with hab | hba
  · exact hRound a b hab
  · rw [seamTaylorMatrix_swap c K a b,hSymm a b]
    exact hRound b a hba


end HlawkaSchatten.MiddlePrimal
end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5500000

def transverseOrbitBox (B : Fin 3 → Fin 3 → RatInterval) (M : RatInterval) :
    Fin 3 → Fin 3 → RatInterval :=
  fun i j => if i=j then (((B 0 0).add (B 1 1)).add (B 2 2)).scale (1/3) else M

theorem transverseOrbitBox_contains {B : Fin 3 → Fin 3 → RatInterval} {M : RatInterval}
    {Y : Triple} (hY : ∀ i j,(B i j).Contains (Y i j))
    (hM : M.Contains (averageOffDiagonal Y)) :
    ∀ i j,(transverseOrbitBox B M i j).Contains (orbitAverage Y i j) := by
  intro i j
  rw [transverseOrbitBox,orbitAverage_apply]
  by_cases h : i=j
  · rw [if_pos h,if_pos h.symm]
    have H := RatInterval.contains_scale
      (RatInterval.contains_add (RatInterval.contains_add (hY 0 0) (hY 1 1)) (hY 2 2)) (1/3)
    convert H using 1
    unfold averageDiagonal
    push_cast
    ring
  · simp only [if_neg h,if_neg (Ne.symm h)]
    exact hM

private theorem transverse_affine_interval {c d t a b : ℝ} (ha : a≤t) (hb : t≤b) :
    min (c+a*d) (c+b*d)≤c+t*d ∧ c+t*d≤max (c+a*d) (c+b*d) := by
  rcases le_total (0:ℝ) d with h | h
  · exact ⟨(min_le_left _ _).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ha h)),
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hb h)).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (add_le_add le_rfl (mul_le_mul_of_nonpos_right hb h)),
      (add_le_add le_rfl (mul_le_mul_of_nonpos_right ha h)).trans (le_max_left _ _)⟩

def transverseChordHull (A B T : RatInterval) : RatInterval :=
  let low (t : ℚ) := (1-t)*A.lo+t*B.lo
  let high (t : ℚ) := (1-t)*A.hi+t*B.hi
  ⟨min (low T.lo) (low T.hi),max (high T.lo) (high T.hi)⟩

theorem transverseChordHull_contains {A B T : RatInterval} {x y t : ℝ}
    (hx : A.Contains x) (hy : B.Contains y) (ht : T.Contains t) (h0 : 0≤t) (h1 : t≤1) :
    (transverseChordHull A B T).Contains ((1-t)*x+t*y) := by
  have hC := sub_nonneg.mpr h1
  have lower := add_le_add (mul_le_mul_of_nonneg_left hx.1 hC) (mul_le_mul_of_nonneg_left hy.1 h0)
  have upper := add_le_add (mul_le_mul_of_nonneg_left hx.2 hC) (mul_le_mul_of_nonneg_left hy.2 h0)
  have L := (transverse_affine_interval (c:=(A.lo:ℝ)) (d:=(B.lo:ℝ)-A.lo) ht.1 ht.2).1
  have U := (transverse_affine_interval (c:=(A.hi:ℝ)) (d:=(B.hi:ℝ)-A.hi) ht.1 ht.2).2
  have E (u v s : ℝ) : u+s*(v-u)=(1-s)*u+s*v := by ring
  simp only [E] at L U
  unfold RatInterval.Contains transverseChordHull
  push_cast
  exact ⟨L.trans lower,upper.trans U⟩

def transversePathBlockIntervals (B : Fin 3 → Fin 3 → RatInterval) (M T : RatInterval)
    (r : Fin 7) (j : Fin 3) : RatInterval :=
  transverseChordHull (blockIntervals (transverseOrbitBox B M) r j) (blockIntervals B r j) T

theorem transverse_blockRows_orbit_line (Y : Triple) (t : ℝ) (r : Fin 7) (j : Fin 3) :
    blockRows (orbitAverage Y+t • (Y-orbitAverage Y)) r j =
      (1-t)*blockRows (orbitAverage Y) r j+t*blockRows Y r j := by
  fin_cases r <;>
    simp [blockRows,HlawkaSchatten.DiagonalRealBundle.totalTriple_eq,Pi.add_apply,Pi.sub_apply,
      Pi.smul_apply,smul_eq_mul,Matrix.vecHead,Matrix.vecTail] <;> ring

theorem transversePathBlockIntervals_contains
    {B : Fin 3 → Fin 3 → RatInterval} {M T : RatInterval} {Y : Triple} {t : ℝ}
    (hY : ∀ i j,(B i j).Contains (Y i j)) (hM : M.Contains (averageOffDiagonal Y))
    (ht : T.Contains t) (h0 : 0≤t) (h1 : t≤1) (r : Fin 7) (j : Fin 3) :
    (transversePathBlockIntervals B M T r j).Contains
      (blockRows (orbitAverage Y+t • (Y-orbitAverage Y)) r j) := by
  rw [transverse_blockRows_orbit_line]
  exact transverseChordHull_contains (blockIntervals_contains (transverseOrbitBox_contains hY hM) r j)
    (blockIntervals_contains hY r j) ht h0 h1

def transverseMeshInterval {n : ℕ} (i : Fin n) : RatInterval :=
  ⟨(i.val:ℚ)/n,((i.val:ℚ)+1)/n⟩

def transverseEntrySplit (B : Fin 3 → Fin 3 → RatInterval) (i j : Fin 3)
    (right : Bool) : Fin 3 → Fin 3 → RatInterval :=
  let c := ((B i j).lo+(B i j).hi)/2
  fun a b => if a=i ∧ b=j then
    if right then ⟨c,(B i j).hi⟩ else ⟨(B i j).lo,c⟩
  else B a b

theorem transverseEntrySplit_covers {B : Fin 3 → Fin 3 → RatInterval} {Y : Triple}
    (hY : ∀ a b,(B a b).Contains (Y a b)) (i j : Fin 3) :
    ∃ right,∀ a b,(transverseEntrySplit B i j right a b).Contains (Y a b) := by
  let c : ℚ := ((B i j).lo+(B i j).hi)/2
  rcases le_total (Y i j) (c:ℝ) with h | h
  · refine ⟨false,fun a b => ?_⟩
    by_cases e : a=i ∧ b=j
    · rcases e with ⟨rfl,rfl⟩
      simpa [transverseEntrySplit,RatInterval.Contains,c] using And.intro (hY a b).1 h
    · simpa only [transverseEntrySplit,if_neg e] using hY a b
  · refine ⟨true,fun a b => ?_⟩
    by_cases e : a=i ∧ b=j
    · rcases e with ⟨rfl,rfl⟩
      simpa [transverseEntrySplit,RatInterval.Contains,c] using And.intro h (hY a b).2
    · simpa only [transverseEntrySplit,if_neg e] using hY a b


end HlawkaSchatten.MiddlePrimal
end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6500000

private abbrev Entry := Fin 3 × Fin 3
private abbrev Box := Fin 3 → Fin 3 → RatInterval

private def offPositions : Finset Entry := Finset.univ.filter (fun ij => ij.1≠ij.2)

private def maskRows (r : Fin 7) : Finset (Fin 3) :=
  ![{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}] r

private def selected (r : Fin 7) (j : Fin 3) : Finset Entry :=
  (((maskRows r).erase j).map ⟨fun i => (i,j),fun _ _ h => congrArg Prod.fst h⟩)

private theorem selected_off (r : Fin 7) (j : Fin 3) : selected r j ⊆ offPositions := by
  intro i hi
  rcases Finset.mem_map.mp hi with ⟨k,hk,rfl⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_erase.mp hk).1⟩

private def entriesSum (Y : Triple) (S : Finset Entry) : ℝ :=
  ∑ i ∈ S, Y i.1 i.2

private def entriesRange (B : Box) (S : Finset Entry) : RatInterval :=
  ⟨∑ i ∈ S,(B i.1 i.2).lo, ∑ i ∈ S,(B i.1 i.2).hi⟩

private theorem entriesRange_contains {B : Box} {Y : Triple}
    (hY : ∀ i j,(B i j).Contains (Y i j)) (S : Finset Entry) :
    (entriesRange B S).Contains (entriesSum Y S) := by
  unfold entriesRange entriesSum RatInterval.Contains
  push_cast
  exact ⟨Finset.sum_le_sum (fun i _ => (hY i.1 i.2).1),
    Finset.sum_le_sum (fun i _ => (hY i.1 i.2).2)⟩

private theorem offSum_eq (Y : Triple) : entriesSum Y offPositions=6*averageOffDiagonal Y := by
  unfold entriesSum offPositions averageOffDiagonal
  rw [Finset.sum_filter,Fintype.sum_prod_type]
  norm_num [Fin.sum_univ_three]
  simp only [if_neg (by decide : (0:Fin 3)≠2),if_neg (by decide : (1:Fin 3)≠2),
    if_neg (by decide : (2:Fin 3)≠0),if_neg (by decide : (2:Fin 3)≠1)]
  ring

private def totalOffRange (B : Box) (M : RatInterval) : RatInterval :=
  let all := entriesRange B offPositions
  ⟨max (6*M.lo) all.lo,min (6*M.hi) all.hi⟩

private theorem totalOff_contains {B : Box} {M : RatInterval} {Y : Triple}
    (hY : ∀ i j,(B i j).Contains (Y i j)) (hM : M.Contains (averageOffDiagonal Y)) :
    (totalOffRange B M).Contains (entriesSum Y offPositions) := by
  have H := entriesRange_contains hY offPositions
  have L : (6:ℝ)*M.lo≤entriesSum Y offPositions := by
    rw [offSum_eq]
    exact mul_le_mul_of_nonneg_left hM.1 (by norm_num)
  have U : entriesSum Y offPositions≤(6:ℝ)*M.hi := by
    rw [offSum_eq]
    exact mul_le_mul_of_nonneg_left hM.2 (by norm_num)
  unfold totalOffRange RatInterval.Contains
  push_cast
  exact ⟨max_le L H.1,le_min U H.2⟩

private def offSubsetRange (B : Box) (S : Finset Entry) (T : RatInterval) : RatInterval :=
  let given := entriesRange B S
  let other := entriesRange B (offPositions \ S)
  ⟨max given.lo (T.lo-other.hi),min given.hi (T.hi-other.lo)⟩

private theorem offSubsetRange_contains {B : Box} {T : RatInterval} {Y : Triple} {S : Finset Entry}
    (hY : ∀ i j,(B i j).Contains (Y i j)) (hs : S⊆offPositions)
    (hT : T.Contains (entriesSum Y offPositions)) :
    (offSubsetRange B S T).Contains (entriesSum Y S) := by
  have H := entriesRange_contains hY S
  have G := entriesRange_contains hY (offPositions \ S)
  have E : entriesSum Y (offPositions \ S)+entriesSum Y S=entriesSum Y offPositions :=
    Finset.sum_sdiff hs
  unfold offSubsetRange RatInterval.Contains
  push_cast
  exact ⟨max_le H.1 (by linarith only [G.2,hT.1,E]),le_min H.2 (by linarith only [G.1,hT.2,E])⟩

private theorem blockRows_eq_sums (Y : Triple) (r : Fin 7) (j : Fin 3) :
    blockRows Y r j=∑ i ∈ maskRows r,Y i j := by
  fin_cases r <;>
    simp [blockRows,maskRows,Matrix.vecHead,Matrix.vecTail,Pi.add_apply,
      HlawkaSchatten.DiagonalRealBundle.totalTriple_eq] <;> ring

private theorem blockRows_eq_diag_off (Y : Triple) (r : Fin 7) (j : Fin 3) :
    blockRows Y r j=(if j∈maskRows r then Y j j else 0)+entriesSum Y (selected r j) := by
  rw [blockRows_eq_sums]
  simp only [entriesSum,selected,Finset.sum_map]
  by_cases h : j∈maskRows r
  · rw [if_pos h,add_comm]
    exact (Finset.sum_erase_add (maskRows r) (fun z => Y z j) h).symm
  · simp only [if_neg h,zero_add,Finset.erase_eq_self.mpr h]
    rfl

private def diagAverageRange (B : Box) : RatInterval :=
  (((B 0 0).add (B 1 1)).add (B 2 2)).scale (1/3)

private theorem diagAverage_contains {B : Box} {Y : Triple} (hY : ∀ i j,(B i j).Contains (Y i j)) :
    (diagAverageRange B).Contains (averageDiagonal Y) := by
  unfold diagAverageRange
  have H := RatInterval.contains_scale
    (RatInterval.contains_add (RatInterval.contains_add (hY 0 0) (hY 1 1)) (hY 2 2)) (1/3)
  convert H using 1
  unfold averageDiagonal
  push_cast
  ring

private def meanFromTotal (T : RatInterval) : RatInterval := T.scale (1/6)

private theorem meanFromTotal_contains {T : RatInterval} {Y : Triple} (hT : T.Contains (entriesSum Y offPositions)) :
    (meanFromTotal T).Contains (averageOffDiagonal Y) := by
  unfold meanFromTotal
  have H := RatInterval.contains_scale hT (1/6)
  rw [offSum_eq] at H
  convert H using 1
  push_cast
  ring

private def coupledPathBlocksFrom (B : Box) (D M T : RatInterval) (r : Fin 7) (j : Fin 3) : RatInterval :=
  let S := selected r j
  let off := totalOffRange B M
  let diag0 := if j∈maskRows r then D else RatInterval.point 0
  let diag1 := if j∈maskRows r then B j j else RatInterval.point 0
  let origin := diag0.add ((meanFromTotal off).scale (S.card:ℚ))
  let target := diag1.add (offSubsetRange B S off)
  transverseChordHull origin target T

private theorem coupledPathBlocksFrom_contains
    {B : Box} {D M T : RatInterval} {Y : Triple} {t : ℝ}
    (hY : ∀ i j,(B i j).Contains (Y i j)) (hM : M.Contains (averageOffDiagonal Y))
    (hD : D.Contains (averageDiagonal Y))
    (ht : T.Contains t) (h0 : 0≤t) (h1 : t≤1) (r : Fin 7) (j : Fin 3) :
    (coupledPathBlocksFrom B D M T r j).Contains
      (blockRows (orbitAverage Y+t • (Y-orbitAverage Y)) r j) := by
  have hT := totalOff_contains hY hM
  have hS := offSubsetRange_contains hY (selected_off r j) hT
  have offMean := meanFromTotal_contains hT
  have hScale := RatInterval.contains_scale offMean ((selected r j).card:ℚ)
  have hOff (i : Entry) (hi : i∈selected r j) : orbitAverage Y i.1 i.2=averageOffDiagonal Y := by
    have h := (Finset.mem_filter.mp (selected_off r j hi)).2
    rw [orbitAverage_apply,if_neg (Ne.symm h)]
  have hOffsum : entriesSum (orbitAverage Y) (selected r j)=
      (((selected r j).card:ℚ):ℝ)*averageOffDiagonal Y := by
    unfold entriesSum
    rw [Finset.sum_congr rfl (fun i hi => hOff i hi)]
    simp
  rw [transverse_blockRows_orbit_line,blockRows_eq_diag_off Y,blockRows_eq_diag_off (orbitAverage Y),hOffsum]
  unfold coupledPathBlocksFrom
  by_cases hh : j∈maskRows r
  · simp only [if_pos hh,orbitAverage_apply]
    exact transverseChordHull_contains (RatInterval.contains_add hD hScale)
      (RatInterval.contains_add (hY j j) hS) ht h0 h1
  · simp only [if_neg hh]
    have hZero : (RatInterval.point 0).Contains (0:ℝ) := by
      simpa only [Rat.cast_zero] using RatInterval.point_contains (0:ℚ)
    exact transverseChordHull_contains (RatInterval.contains_add hZero hScale)
      (RatInterval.contains_add hZero hS) ht h0 h1

def transverseCoupledPathBlocks (B : Box) (M T : RatInterval) (r : Fin 7) (j : Fin 3) : RatInterval :=
  coupledPathBlocksFrom B (diagAverageRange B) M T r j

theorem transverseCoupledPathBlocks_contains
    {B : Box} {M T : RatInterval} {Y : Triple} {t : ℝ}
    (hY : ∀ i j,(B i j).Contains (Y i j)) (hM : M.Contains (averageOffDiagonal Y))
    (ht : T.Contains t) (h0 : 0≤t) (h1 : t≤1) (r : Fin 7) (j : Fin 3) :
    (transverseCoupledPathBlocks B M T r j).Contains
      (blockRows (orbitAverage Y+t • (Y-orbitAverage Y)) r j) :=
  coupledPathBlocksFrom_contains hY hM (diagAverage_contains hY) ht h0 h1 r j

def transverseCoupledDiagonalPathBlocks (B : Box) (D M T : RatInterval)
    (r : Fin 7) (j : Fin 3) : RatInterval :=
  let J := diagAverageRange B
  coupledPathBlocksFrom B ⟨max D.lo J.lo,min D.hi J.hi⟩ M T r j

theorem transverseCoupledDiagonalPathBlocks_contains
    {B : Box} {D M T : RatInterval} {Y : Triple} {t : ℝ}
    (hY : ∀ i j,(B i j).Contains (Y i j)) (hM : M.Contains (averageOffDiagonal Y))
    (hD : D.Contains (averageDiagonal Y))
    (ht : T.Contains t) (h0 : 0≤t) (h1 : t≤1) (r : Fin 7) (j : Fin 3) :
    (transverseCoupledDiagonalPathBlocks B D M T r j).Contains
      (blockRows (orbitAverage Y+t • (Y-orbitAverage Y)) r j) := by
  have hJ := diagAverage_contains hY
  have h : (⟨max D.lo (diagAverageRange B).lo,min D.hi (diagAverageRange B).hi⟩ : RatInterval).Contains
      (averageDiagonal Y) := by
    unfold RatInterval.Contains
    push_cast
    exact ⟨max_le hD.1 hJ.1,le_min hD.2 hJ.2⟩
  exact coupledPathBlocksFrom_contains hY hM h ht h0 h1 r j

def transverseDiagMeanBoxAdmissible (B : Box) (D : RatInterval) : Prop :=
  D.lo≤(diagAverageRange B).hi ∧ (diagAverageRange B).lo≤D.hi

instance (B : Box) (D : RatInterval) : Decidable (transverseDiagMeanBoxAdmissible B D) := by
  unfold transverseDiagMeanBoxAdmissible
  infer_instance

theorem transverseDiagMeanBoxAdmissible_of_contains {B : Box} {D : RatInterval} {Y : Triple}
    (hY : ∀ i j,(B i j).Contains (Y i j)) (hD : D.Contains (averageDiagonal Y)) :
    transverseDiagMeanBoxAdmissible B D := by
  have hJ := diagAverage_contains hY
  exact ⟨by exact_mod_cast hD.1.trans hJ.2,by exact_mod_cast hJ.1.trans hD.2⟩

private def diagonalPositions : Finset Entry :=
  Finset.univ.map ⟨fun i => (i,i),fun _ _ h => congrArg Prod.fst h⟩

private theorem diagonalSum_eq (Y : Triple) :
    entriesSum Y diagonalPositions=3*averageDiagonal Y := by
  simp only [entriesSum,diagonalPositions,Finset.sum_map,Fin.sum_univ_three,averageDiagonal]
  change Y 0 0+Y 1 1+Y 2 2=3*((Y 0 0+Y 1 1+Y 2 2)/3)
  ring

def transverseDiagMeanContractBox (B : Box) (D : RatInterval) : Box :=
  fun i j => if i=j then
    let other := entriesRange B (diagonalPositions.erase (i,j))
    ⟨max (B i j).lo (3*D.lo-other.hi),min (B i j).hi (3*D.hi-other.lo)⟩
  else B i j

theorem transverseDiagMeanContractBox_contains {B : Box} {D : RatInterval} {Y : Triple}
    (hY : ∀ i j,(B i j).Contains (Y i j)) (hD : D.Contains (averageDiagonal Y)) :
    ∀ i j,(transverseDiagMeanContractBox B D i j).Contains (Y i j) := by
  intro i j
  by_cases h : i=j
  · have hm : (i,j)∈diagonalPositions :=
      Finset.mem_map.mpr ⟨i,Finset.mem_univ _,Prod.ext rfl h⟩
    have hRest := entriesRange_contains hY (diagonalPositions.erase (i,j))
    have E : entriesSum Y (diagonalPositions.erase (i,j))+Y i j=entriesSum Y diagonalPositions :=
      Finset.sum_erase_add diagonalPositions (fun ij => Y ij.1 ij.2) hm
    rw [diagonalSum_eq] at E
    unfold transverseDiagMeanContractBox RatInterval.Contains
    rw [if_pos h]
    push_cast
    exact ⟨max_le (hY i j).1 (by linarith only [E,hRest.2,hD.1]),
      le_min (hY i j).2 (by linarith only [E,hRest.1,hD.2])⟩
  · simpa only [transverseDiagMeanContractBox,if_neg h] using hY i j

def transverseMeanContractBox (B : Box) (M : RatInterval) : Box :=
  fun i j => if i=j then B i j else offSubsetRange B {(i,j)} (M.scale 6)

theorem transverseMeanContractBox_contains {B : Box} {M : RatInterval} {Y : Triple}
    (hY : ∀ i j,(B i j).Contains (Y i j)) (hM : M.Contains (averageOffDiagonal Y)) :
    ∀ i j,(transverseMeanContractBox B M i j).Contains (Y i j) := by
  intro i j
  by_cases h : i=j
  · simpa [transverseMeanContractBox,h] using hY i j
  have H := RatInterval.contains_scale hM (6:ℚ)
  have T : (M.scale 6).Contains (entriesSum Y offPositions) := by
    rw [offSum_eq]
    simpa only [Rat.cast_ofNat] using H
  have ss : ({(i,j)}:Finset Entry)⊆offPositions := by
    rw [Finset.singleton_subset_iff]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
  simpa only [transverseMeanContractBox,if_neg h,entriesSum,Finset.sum_singleton] using
    offSubsetRange_contains hY ss T

def transverseMeanBoxAdmissible (B : Box) (M : RatInterval) : Prop :=
  6*M.lo≤(entriesRange B offPositions).hi ∧ (entriesRange B offPositions).lo≤6*M.hi

instance (B : Box) (M : RatInterval) : Decidable (transverseMeanBoxAdmissible B M) := by
  unfold transverseMeanBoxAdmissible
  infer_instance

theorem transverseMeanBoxAdmissible_of_contains {B : Box} {M : RatInterval} {Y : Triple}
    (hY : ∀ i j,(B i j).Contains (Y i j)) (hM : M.Contains (averageOffDiagonal Y)) :
    transverseMeanBoxAdmissible B M := by
  have H := entriesRange_contains hY offPositions
  rw [offSum_eq] at H
  have L := (mul_le_mul_of_nonneg_left hM.1 (by norm_num : (0:ℝ)≤6)).trans H.2
  have U := H.1.trans (mul_le_mul_of_nonneg_left hM.2 (by norm_num : (0:ℝ)≤6))
  exact ⟨by exact_mod_cast L,by exact_mod_cast U⟩


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold HlawkaSchatten.MiddlePrimal
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 30000000

namespace HlawkaSchatten.MiddlePrimal.Hlawka320StrongSlice2

def P : RatInterval := ⟨(16/5:ℚ),(33/10:ℚ)⟩
def K : RatInterval := ⟨(11629/10000:ℚ),(11993/10000:ℚ)⟩
def M : RatInterval := ⟨(41/50:ℚ),(41/50:ℚ)⟩
def D : RatInterval := ⟨(-121/200:ℚ),(-117/200:ℚ)⟩
def budget : ℝ := ((0:ℚ):ℝ)

def seedBox (i : Fin 104) : Fin 3 → Fin 3 → RatInterval :=
  seamTransverseGridCell ((21/40:ℚ)) ((18/25:ℚ)) ((18/25:ℚ)) ((91/100:ℚ)) (middleHessianRepresentative i)

abbrev SeedSlack (i : Fin 104) := SeamIntegratedDiagSlackOn ((21/40:ℚ)) ((18/25:ℚ)) ((18/25:ℚ)) ((91/100:ℚ)) P M D K budget (seedBox i)

end HlawkaSchatten.MiddlePrimal.Hlawka320StrongSlice2
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold HlawkaSchatten.MiddlePrimal
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 30000000

namespace HlawkaSchatten.MiddlePrimal.Hlawka320StrongSlice2

local instance : DecidableEq RatInterval :=
  fun x y => decidable_of_iff (x.lo=y.lo ∧ x.hi=y.hi) (by cases x; cases y; simp)
open scoped BigOperators

theorem transverse_round_of_weighted_steps {n : ℕ} (c : TransverseTaylorCell n)
    (K : RatInterval) (a b : Fin 7) (r : Fin n → ℤ)
    (hStep : ∀ i : Fin n,
      (r i : ℚ) ≤ 1000 * transverseScale *
          (TransverseTaylorCell.weightNumerator i * (c.path i).matrix K a b) ∧
      1000 * transverseScale *
          (TransverseTaylorCell.weightNumerator i * (c.path i).matrix K a b) ≤ (r i : ℚ) + 1)
    (hLower : 1000 * ((c.rounded a b : ℚ) - 1) ≤ ∑ i : Fin n, (r i : ℚ))
    (hUpper : (∑ i : Fin n, (r i : ℚ)) + n ≤ 1000 * ((c.rounded a b : ℚ) + 1)) :
    |transverseScale * c.matrix K a b - (c.rounded a b : ℚ)| ≤ 1 := by
  have hMatrix : 1000 * (transverseScale * c.matrix K a b) =
      ∑ i : Fin n, 1000 * transverseScale *
        (TransverseTaylorCell.weightNumerator i * (c.path i).matrix K a b) := by
    rw [← Finset.mul_sum, TransverseTaylorCell.matrix, mul_assoc]
  have hlo : (∑ i : Fin n, (r i : ℚ)) ≤ 1000 * (transverseScale * c.matrix K a b) := by
    rw [hMatrix]
    exact Finset.sum_le_sum fun i _ ↦ (hStep i).1
  have hup : 1000 * (transverseScale * c.matrix K a b) ≤ (∑ i : Fin n, (r i : ℚ)) + n := by
    rw [hMatrix]
    calc
      _ ≤ ∑ i : Fin n, ((r i : ℚ) + 1) := Finset.sum_le_sum fun i _ ↦ (hStep i).2
      _ = _ := by simp [Finset.sum_add_distrib]
  apply abs_le.mpr
  constructor
  · linarith only [hLower, hlo]
  · linarith only [hUpper, hup]


private def path97_0 : TransverseBlockModel where
  bounds := ![![⟨(-3879/6400:ℚ),(-93/160:ℚ)⟩,⟨(651/800:ℚ),(41/50:ℚ)⟩,⟨(2623/3200:ℚ),(1321/1600:ℚ)⟩],![⟨(651/800:ℚ),(41/50:ℚ)⟩,⟨(-3879/6400:ℚ),(-93/160:ℚ)⟩,⟨(2623/3200:ℚ),(1321/1600:ℚ)⟩],![⟨(1329/6400:ℚ),(763/3200:ℚ)⟩,⟨(1329/6400:ℚ),(763/3200:ℚ)⟩,⟨(2623/1600:ℚ),(1321/800:ℚ)⟩],![⟨(651/800:ℚ),(41/50:ℚ)⟩,⟨(2623/3200:ℚ),(1321/1600:ℚ)⟩,⟨(-3879/6400:ℚ),(-93/160:ℚ)⟩],![⟨(1329/6400:ℚ),(763/3200:ℚ)⟩,⟨(5227/3200:ℚ),(1053/640:ℚ)⟩,⟨(1367/6400:ℚ),(391/1600:ℚ)⟩],![⟨(651/400:ℚ),(41/25:ℚ)⟩,⟨(1367/6400:ℚ),(391/1600:ℚ)⟩,⟨(1367/6400:ℚ),(391/1600:ℚ)⟩],![⟨(6537/6400:ℚ),(1693/1600:ℚ)⟩,⟨(263/256:ℚ),(681/640:ℚ)⟩,⟨(6613/6400:ℚ),(107/100:ℚ)⟩]]
  powers := ![⟨![⟨(1668775009678,1761819817972),(1915937591434,2014314959028)⟩,⟨(5065476503562,5170960318469),(5195001925547,5299126995064)⟩,⟨(5188471439936,5292667353721),(5313532672466,5416329441071)⟩],![⟨(4939373366608,5214774810966),(5215569624155,5483372715661)⟩,⟨(7649592526398,7808888142830),(7726058782790,7880914626804)⟩,⟨(7722231304813,7877310687357),(7795028106224,7945832429806)⟩],⟨(13454996092258,13477422040671),(15027431955869,15061817793255)⟩⟩,⟨![⟨(5065476503562,5170960318469),(5195001925547,5299126995064)⟩,⟨(1668775009678,1761819817972),(1915937591434,2014314959028)⟩,⟨(5188471439936,5292667353721),(5313532672466,5416329441071)⟩],![⟨(7649592526398,7808888142830),(7726058782790,7880914626804)⟩,⟨(4939373366608,5214774810966),(5215569624155,5483372715661)⟩,⟨(7722231304813,7877310687357),(7795028106224,7945832429806)⟩],⟨(13454996092258,13477422040671),(15027431955869,15061817793255)⟩⟩,⟨![⟨(55877700164,65388898606),(88173087159,101765036063)⟩,⟨(55877700164,65388898606),(88173087159,101765036063)⟩,⟨(48637426262111,51102061016631),(49773829752628,52333808518671)⟩],![⟨(1295831428888,1516400812144),(1550911183046,1789985329467)⟩,⟨(1295831428888,1516400812144),(1550911183046,1789985329467)⟩,⟨(18097307656731,19014363858960),(18254729282395,19193610609694)⟩],⟨(144858795230281,147048199433052),(164357628409571,166960017005236)⟩⟩,⟨![⟨(5065476503562,5170960318469),(5195001925547,5299126995064)⟩,⟨(5188471439936,5292667353721),(5313532672466,5416329441071)⟩,⟨(1668775009678,1761819817972),(1915937591434,2014314959028)⟩],![⟨(7649592526398,7808888142830),(7726058782790,7880914626804)⟩,⟨(7722231304813,7877310687357),(7795028106224,7945832429806)⟩,⟨(4939373366608,5214774810966),(5215569624155,5483372715661)⟩],⟨(13454996092258,13477422040671),(15027431955869,15061817793255)⟩⟩,⟨![⟨(55877700164,65388898606),(88173087159,101765036063)⟩,⟨(48075971570929,50493830966845),(49203372480015,51715378877846)⟩,⟨(61325653369,71562141748),(95628502867,110098570238)⟩],![⟨(1295831428888,1516400812144),(1550911183046,1789985329467)⟩,⟨(18018682222591,18924886271940),(18175990064847,19103938720164)⟩,⟨(1344203750361,1568578466485),(1601304068799,1843606071427)⟩],⟨(142081683941180,144213448415041),(161149700380651,163683189380488)⟩⟩,⟨![⟨(47518988892624,49890664786338),(48696787697183,51166380783646)⟩,⟨(61325653369,71562141748),(95628502867,110098570238)⟩,⟨(61325653369,71562141748),(95628502867,110098570238)⟩],![⟨(17940113928045,18835506206485),(18105587335359,19023788215217)⟩,⟨(1344203750361,1568578466485),(1601304068799,1843606071427)⟩,⟨(1344203750361,1568578466485),(1601304068799,1843606071427)⟩],⟨(139348585460008,141423927251643),(158328414786291,160801610753508)⟩⟩,⟨![⟨(10701267866471,10723957551220),(11981696689442,12049583040400)⟩,⟨(10901606608276,10931055126118),(12198174487127,12274153638957)⟩,⟨(11104508884390,11140923978485),(12417326157592,12501624963730)⟩],![⟨(10257421764065,10279170370778),(10701492970420,10762125894653)⟩,⟨(10329015753878,10356917531630),(10773593014348,10840698830900)⟩,⟨(10400692546982,10434799611210),(10845773567641,10919403409669)⟩],⟨(73869437109217,74703049272391),(90234599923674,91355424052323)⟩⟩]
  eps := ![![(101/6250:ℚ),(319/20000:ℚ),(1/100:ℚ)],![(101/6250:ℚ),(1/100:ℚ),(319/20000:ℚ)],![(8451/100000:ℚ),(599/50000:ℚ),(599/50000:ℚ)],![(1/100:ℚ),(101/6250:ℚ),(319/20000:ℚ)],![(601/50000:ℚ),(417/5000:ℚ),(1201/100000:ℚ)],![(1223/100000:ℚ),(1223/100000:ℚ),(1029/12500:ℚ)],![(2033/100000:ℚ),(2027/100000:ℚ),(1011/50000:ℚ)]]

private def path97_1 : TransverseBlockModel where
  bounds := ![![⟨(-1943/3200:ℚ),(-231/400:ℚ)⟩,⟨(323/400:ℚ),(2623/3200:ℚ)⟩,⟨(1311/1600:ℚ),(133/160:ℚ)⟩],![⟨(323/400:ℚ),(2623/3200:ℚ)⟩,⟨(-1943/3200:ℚ),(-231/400:ℚ)⟩,⟨(1311/1600:ℚ),(133/160:ℚ)⟩],![⟨(641/3200:ℚ),(387/1600:ℚ)⟩,⟨(641/3200:ℚ),(387/1600:ℚ)⟩,⟨(1311/800:ℚ),(133/80:ℚ)⟩],![⟨(323/400:ℚ),(2623/3200:ℚ)⟩,⟨(1311/1600:ℚ),(133/160:ℚ)⟩,⟨(-1943/3200:ℚ),(-231/400:ℚ)⟩],![⟨(641/3200:ℚ),(387/1600:ℚ)⟩,⟨(2603/1600:ℚ),(2641/1600:ℚ)⟩,⟨(679/3200:ℚ),(203/800:ℚ)⟩],![⟨(323/200:ℚ),(2623/1600:ℚ)⟩,⟨(679/3200:ℚ),(203/800:ℚ)⟩,⟨(679/3200:ℚ),(203/800:ℚ)⟩],![⟨(129/128:ℚ),(849/800:ℚ)⟩,⟨(3263/3200:ℚ),(1717/1600:ℚ)⟩,⟨(3301/3200:ℚ),(217/200:ℚ)⟩]]
  powers := ![⟨![⟨(1633509115282,1725704229088),(1927370970691,2025970098598)⟩,⟨(4938219070584,5044941088647),(5188471439936,5292667353721)⟩,⟨(5181946678127,5286213128030),(5433935416477,5535301822896)⟩],![⟨(4897986515343,5174428452501),(5227808480947,5495249137113)⟩,⟨(7573302258178,7736972214661),(7722231304813,7877310687357)⟩,⟨(7718404264570,7873707022696),(7864138541570,8010838750982)⟩],⟨(13134636946140,13154749923077),(15275613504281,15311974660689)⟩⟩,⟨![⟨(4938219070584,5044941088647),(5188471439936,5292667353721)⟩,⟨(1633509115282,1725704229088),(1927370970691,2025970098598)⟩,⟨(5181946678127,5286213128030),(5433935416477,5535301822896)⟩],![⟨(7573302258178,7736972214661),(7722231304813,7877310687357)⟩,⟨(4897986515343,5174428452501),(5227808480947,5495249137113)⟩,⟨(7718404264570,7873707022696),(7864138541570,8010838750982)⟩],⟨(13134636946140,13154749923077),(15275613504281,15311974660689)⟩⟩,⟨![⟨(49617693146,58272783559),(92437936429,106534713815)⟩,⟨(49617693146,58272783559),(92437936429,106534713815)⟩,⟨(48578114594635,51037797624234),(50867136786963,53519673843803)⟩],![⟨(1236575012800,1452277675594),(1580040711115,1820996784138)⟩,⟨(1236575012800,1452277675594),(1580040711115,1820996784138)⟩,⟨(18089028609393,19004940580531),(18404074590794,19363780462454)⟩],⟨(144498782972542,146680697688757),(170717615243679,173457657728145)⟩⟩,⟨![⟨(4938219070584,5044941088647),(5188471439936,5292667353721)⟩,⟨(5181946678127,5286213128030),(5433935416477,5535301822896)⟩,⟨(1633509115282,1725704229088),(1927370970691,2025970098598)⟩],![⟨(7573302258178,7736972214661),(7722231304813,7877310687357)⟩,⟨(7718404264570,7873707022696),(7864138541570,8010838750982)⟩,⟨(4897986515343,5174428452501),(5227808480947,5495249137113)⟩],⟨(13134636946140,13154749923077),(15275613504281,15311974660689)⟩⟩,⟨![⟨(49617693146,58272783559),(92437936429,106534713815)⟩,⟨(47460618485655,49827467207009),(49713568605626,52268469227399)⟩,⟨(60003326353,70065358274),(108277935851,124193641978)⟩],![⟨(1236575012800,1452277675594),(1580040711115,1820996784138)⟩,⟨(17931846911956,18826103461689),(18246438273341,19184166901507)⟩,⟨(1332710240228,1556194066718),(1681620008870,1928800283068)⟩],⟨(138996345808099,141064438095385),(164156325830738,166754380239150)⟩⟩,⟨![⟨(46360924236667,48637286564996),(48637426262111,51102061016631)⟩,⟨(60003326353,70065358274),(108277935851,124193641978)⟩,⟨(60003326353,70065358274),(108277935851,124193641978)⟩],![⟨(17774894511273,18647657531463),(18097307656731,19014363858960)⟩,⟨(1332710240228,1556194066718),(1681620008870,1928800283068)⟩,⟨(1332710240228,1556194066718),(1681620008870,1928800283068)⟩],⟨(133667631919792,135626684243162),(158140607948635,160609800512592)⟩⟩,⟨![⟨(10252155153985,10260136630358),(12095300160391,12167417794117)⟩,⟨(10643750985001,10664522504821),(12533749193837,12622518947055)⟩,⟨(11045509340112,11079886250986),(12983003141777,13089351670285)⟩],![⟨(10093823090132,10101681302313),(10739430304134,10803463630371)⟩,⟨(10236712696719,10256689872150),(10883795548989,10960879574687)⟩,⟨(10379935508582,10412240955698),(11028480657289,11118818977073)⟩],⟨(70973731874747,71758561244106),(94635276978992,95836368209410)⟩⟩]
  eps := ![![(2163/100000:ℚ),(2129/100000:ℚ),(1/100:ℚ)],![(2163/100000:ℚ),(1/100:ℚ),(2129/100000:ℚ)],![(1439/12500:ℚ),(919/50000:ℚ),(919/50000:ℚ)],![(1/100:ℚ),(2163/100000:ℚ),(2129/100000:ℚ)],![(1851/100000:ℚ),(11209/100000:ℚ),(1847/100000:ℚ)],![(939/50000:ℚ),(939/50000:ℚ),(437/4000:ℚ)],![(593/20000:ℚ),(737/25000:ℚ),(733/25000:ℚ)]]

private def path97_2 : TransverseBlockModel where
  bounds := ![![⟨(-3893/6400:ℚ),(-459/800:ℚ)⟩,⟨(641/800:ℚ),(1311/1600:ℚ)⟩,⟨(2621/3200:ℚ),(1339/1600:ℚ)⟩],![⟨(641/800:ℚ),(1311/1600:ℚ)⟩,⟨(-3893/6400:ℚ),(-459/800:ℚ)⟩,⟨(2621/3200:ℚ),(1339/1600:ℚ)⟩],![⟨(247/1280:ℚ),(157/640:ℚ)⟩,⟨(247/1280:ℚ),(157/640:ℚ)⟩,⟨(2621/1600:ℚ),(1339/800:ℚ)⟩],![⟨(641/800:ℚ),(1311/1600:ℚ)⟩,⟨(2621/3200:ℚ),(1339/1600:ℚ)⟩,⟨(-3893/6400:ℚ),(-459/800:ℚ)⟩],![⟨(247/1280:ℚ),(157/640:ℚ)⟩,⟨(1037/640:ℚ),(5299/3200:ℚ)⟩,⟨(1349/6400:ℚ),(421/1600:ℚ)⟩],![⟨(641/400:ℚ),(1311/800:ℚ)⟩,⟨(1349/6400:ℚ),(421/1600:ℚ)⟩,⟨(1349/6400:ℚ),(421/1600:ℚ)⟩],![⟨(6363/6400:ℚ),(1703/1600:ℚ)⟩,⟨(6477/6400:ℚ),(3463/3200:ℚ)⟩,⟨(6591/6400:ℚ),(11/10:ℚ)⟩]]
  powers := ![⟨![⟨(1598766005131,1690100909053),(1938851817587,2037671518473)⟩,⟨(4813207007764,4921049528733),(5181946678127,5286213128030)⟩,⟨(5175427637284,5279764315512),(5556226754602,5656058620686)⟩],![⟨(4856680209817,5134134458225),(5240053953426,5507129838028)⟩,⟨(7497188930540,7665167526337),(7718404264570,7873707022696)⟩,⟨(7714577662179,7870103632902),(7933389419714,8075933110804)⟩],⟨(12822609449260,12840512057418),(15529155555377,15567558246984)⟩⟩,⟨![⟨(4813207007764,4921049528733),(5181946678127,5286213128030)⟩,⟨(1598766005131,1690100909053),(1938851817587,2037671518473)⟩,⟨(5175427637284,5279764315512),(5556226754602,5656058620686)⟩],![⟨(7497188930540,7665167526337),(7718404264570,7873707022696)⟩,⟨(4856680209817,5134134458225),(5240053953426,5507129838028)⟩,⟨(7714577662179,7870103632902),(7933389419714,8075933110804)⟩],⟨(12822609449260,12840512057418),(15529155555377,15567558246984)⟩⟩,⟨![⟨(43863880115,51708072322),(96844494988,111455876350)⟩,⟨(43863880115,51708072322),(96844494988,111455876350)⟩,⟨(48518852671988,50973590578516),(51976841866777,54724140225664)⟩],![⟨(1177966876745,1388623083327),(1609294703551,1852096513132)⟩,⟨(1177966876745,1388623083327),(1609294703551,1852096513132)⟩,⟨(18080750193537,18995518380219),(18553622158888,19534296125946)⟩],⟨(144144451002020,146318999418153),(177278541177089,180162010004303)⟩⟩,⟨![⟨(4813207007764,4921049528733),(5181946678127,5286213128030)⟩,⟨(5175427637284,5279764315512),(5556226754602,5656058620686)⟩,⟨(1598766005131,1690100909053),(1938851817587,2037671518473)⟩],![⟨(7497188930540,7665167526337),(7718404264570,7873707022696)⟩,⟨(7714577662179,7870103632902),(7933389419714,8075933110804)⟩,⟨(4856680209817,5134134458225),(5240053953426,5507129838028)⟩],⟨(12822609449260,12840512057418),(15529155555377,15567558246984)⟩⟩,⟨![⟨(43863880115,51708072322),(96844494988,111455876350)⟩,⟨(46850702113986,49167257214610),(50227390071192,52825669017979)⟩,⟨(58701002708,68590239958),(122049210232,139482191476)⟩],![⟨(1177966876745,1388623083327),(1609294703551,1852096513132)⟩,⟨(17845081628620,18727440120652),(18316931843702,19264472584160)⟩,⟨(1321239559139,1543826071441),(1762831276048,2014626470031)⟩],⟨(135967797964921,137973771492253),(167214552324846,169878604077050)⟩⟩,⟨![⟨(45222411988100,47406023343066),(48578114594635,51037797624234)⟩,⟨(58701002708,68590239958),(122049210232,139482191476)⟩,⟨(58701002708,68590239958),(122049210232,139482191476)⟩],![⟨(17609930656554,18460244535257),(18089028609393,19004940580531)⟩,⟨(1321239559139,1543826071441),(1762831276048,2014626470031)⟩,⟨(1321239559139,1543826071441),(1762831276048,2014626470031)⟩],⟨(128176837275868,130024806292168),(157965583700475,160431046493240)⟩⟩,⟨![⟨(9810483970995,9816173764544),(12209641967301,12286053312600)⟩,⟨(10390119769911,10402553214908),(12875616784063,12977716827326)⟩,⟨(10986725666067,11019081982931),(13566149306100,13696066657896)⟩],![⟨(9924909012694,9930665169417),(10777389986822,10844837899702)⟩,⟨(10144548146876,10156687726033),(10994184374147,11081365184129)⟩,⟨(10359185385949,10389693573283),(11211693641405,11319063353634)⟩],⟨(68169199040149,68907424034568),(99235349849283,100521594843279)⟩⟩]
  eps := ![![(2713/100000:ℚ),(2663/100000:ℚ),(177/12500:ℚ)],![(2713/100000:ℚ),(177/12500:ℚ),(2663/100000:ℚ)],![(14627/100000:ℚ),(99/4000:ℚ),(99/4000:ℚ)],![(177/12500:ℚ),(2713/100000:ℚ),(2663/100000:ℚ)],![(2501/100000:ℚ),(281/2000:ℚ),(623/25000:ℚ)],![(2537/100000:ℚ),(2537/100000:ℚ),(1691/12500:ℚ)],![(3901/100000:ℚ),(967/25000:ℚ),(959/25000:ℚ)]]

private def path97_3 : TransverseBlockModel where
  bounds := ![![⟨(-39/64:ℚ),(-57/100:ℚ)⟩,⟨(159/200:ℚ),(2621/3200:ℚ)⟩,⟨(131/160:ℚ),(337/400:ℚ)⟩],![⟨(159/200:ℚ),(2621/3200:ℚ)⟩,⟨(-39/64:ℚ),(-57/100:ℚ)⟩,⟨(131/160:ℚ),(337/400:ℚ)⟩],![⟨(297/1600:ℚ),(199/800:ℚ)⟩,⟨(297/1600:ℚ),(199/800:ℚ)⟩,⟨(131/80:ℚ),(337/200:ℚ)⟩],![⟨(159/200:ℚ),(2621/3200:ℚ)⟩,⟨(131/160:ℚ),(337/400:ℚ)⟩,⟨(-39/64:ℚ),(-57/100:ℚ)⟩],![⟨(297/1600:ℚ),(199/800:ℚ)⟩,⟨(1291/800:ℚ),(1329/800:ℚ)⟩,⟨(67/320:ℚ),(109/400:ℚ)⟩],![⟨(159/100:ℚ),(2621/1600:ℚ)⟩,⟨(67/320:ℚ),(109/400:ℚ)⟩,⟨(67/320:ℚ),(109/400:ℚ)⟩],![⟨(1569/1600:ℚ),(427/400:ℚ)⟩,⟨(1607/1600:ℚ),(873/800:ℚ)⟩,⟨(329/320:ℚ),(223/200:ℚ)⟩]]
  powers := ![⟨![⟨(1564541270427,1655005868764),(1950380243307,2049419318709)⟩,⟨(4690417748714,4799265892454),(5175427637284,5279764315512)⟩,⟨(5168914314569,5273320913690),(5680423317587,5778614334203)⟩],![⟨(4815454818183,5093893101763),(5252306033262,5519014812248)⟩,⟨(7421253508508,7593474771494),(7714577662179,7870103632902)⟩,⟨(7710751497756,7866500518062),(8002780079194,8141115035550)⟩],⟨(12518724360656,12534515518249),(15788156928381,15828669291890)⟩⟩,⟨![⟨(4690417748714,4799265892454),(5175427637284,5279764315512)⟩,⟨(1564541270427,1655005868764),(1950380243307,2049419318709)⟩,⟨(5168914314569,5273320913690),(5680423317587,5778614334203)⟩],![⟨(7421253508508,7593474771494),(7714577662179,7870103632902)⟩,⟨(4815454818183,5093893101763),(5252306033262,5519014812248)⟩,⟨(7710751497756,7866500518062),(8002780079194,8141115035550)⟩],⟨(12518724360656,12534515518249),(15788156928381,15828669291890)⟩⟩,⟨![⟨(38592271369,45670597489),(101395386516,116531110767)⟩,⟨(38592271369,45670597489),(101395386516,116531110767)⟩,⟨(48459640471404,50909439851543),(53103078238870,55947371463070)⟩],![⟨(1120024200586,1325451252901),(1638671936842,1883283525423)⟩,⟨(1120024200586,1325451252901),(1638671936842,1883283525423)⟩,⟨(18072472409356,18986097258312),(18703370898350,19705155971461)⟩],⟨(143795543540035,145962843302964),(184045343965468,187078198281507)⟩⟩,⟨![⟨(4690417748714,4799265892454),(5175427637284,5279764315512)⟩,⟨(5168914314569,5273320913690),(5680423317587,5778614334203)⟩,⟨(1564541270427,1655005868764),(1950380243307,2049419318709)⟩],![⟨(7421253508508,7593474771494),(7714577662179,7870103632902)⟩,⟨(7710751497756,7866500518062),(8002780079194,8141115035550)⟩,⟨(4815454818183,5093893101763),(5252306033262,5519014812248)⟩],⟨(12518724360656,12534515518249),(15788156928381,15828669291890)⟩⟩,⟨![⟨(38592271369,45670597489),(101395386516,116531110767)⟩,⟨(46246196149779,48513168739176),(50744850882903,53386995451859)⟩,⟨(57418510265,67136614615),(136996499974,156017322753)⟩],![⟨(1120024200586,1325451252901),(1638671936842,1883283525423)⟩,⟨(17758386599389,18628896587334),(18387470659472,19344855593994)⟩,⟨(1309791813602,1531474568154),(1844915410826,2101066546609)⟩],⟨(132995118794671,134940495136228),(170325343440919,173056855860096)⟩⟩,⟨![⟨(44103270686827,46196652860681),(48518852671988,50973590578516)⟩,⟨(57418510265,67136614615),(136996499974,156017322753)⟩,⟨(57418510265,67136614615),(136996499974,156017322753)⟩],![⟨(17445223957448,18273269594036),(18080750193537,18995518380219)⟩,⟨(1309791813602,1531474568154),(1844915410826,2101066546609)⟩,⟨(1309791813602,1531474568154),(1844915410826,2101066546609)⟩],⟨(122871244927443,124613156316467),(157803876202371,160265893992002)⟩⟩,⟨![⟨(9374751640831,9393111442955),(12324724719901,12405492662555)⟩,⟨(10140674929319,10145102764280),(13223841083182,13339822385395)⟩,⟨(10928157430717,10958510668771),(14167054859198,14322111892770)⟩],![⟨(9748860348559,9767952816688),(10815371965974,10886248627529)⟩,⟨(10052522942004,10056912286189),(11104758240713,11202153869821)⟩,⟨(10338442188315,10367157477132),(11395406993262,11520128611290)⟩],⟨(65448413997449,66142055187465),(104042451840141,105418985030276)⟩⟩]
  eps := ![![(3267/100000:ℚ),(639/20000:ℚ),(471/25000:ℚ)],![(3267/100000:ℚ),(471/25000:ℚ),(639/20000:ℚ)],![(8899/50000:ℚ),(3109/100000:ℚ),(3109/100000:ℚ)],![(471/25000:ℚ),(3267/100000:ℚ),(639/20000:ℚ)],![(197/6250:ℚ),(527/3125:ℚ),(1569/50000:ℚ)],![(3199/100000:ℚ),(3199/100000:ℚ),(4011/25000:ℚ)],![(2421/50000:ℚ),(2393/50000:ℚ),(4733/100000:ℚ)]]

private def path97_4 : TransverseBlockModel where
  bounds := ![![⟨(-3907/6400:ℚ),(-453/800:ℚ)⟩,⟨(631/800:ℚ),(131/160:ℚ)⟩,⟨(2619/3200:ℚ),(1357/1600:ℚ)⟩],![⟨(631/800:ℚ),(131/160:ℚ)⟩,⟨(-3907/6400:ℚ),(-453/800:ℚ)⟩,⟨(2619/3200:ℚ),(1357/1600:ℚ)⟩],![⟨(1141/6400:ℚ),(807/3200:ℚ)⟩,⟨(1141/6400:ℚ),(807/3200:ℚ)⟩,⟨(2619/1600:ℚ),(1357/800:ℚ)⟩],![⟨(631/800:ℚ),(131/160:ℚ)⟩,⟨(2619/3200:ℚ),(1357/1600:ℚ)⟩,⟨(-3907/6400:ℚ),(-453/800:ℚ)⟩],![⟨(1141/6400:ℚ),(807/3200:ℚ)⟩,⟨(5143/3200:ℚ),(5333/3200:ℚ)⟩,⟨(1331/6400:ℚ),(451/1600:ℚ)⟩],![⟨(631/400:ℚ),(131/80:ℚ)⟩,⟨(1331/6400:ℚ),(451/1600:ℚ)⟩,⟨(1331/6400:ℚ),(451/1600:ℚ)⟩],![⟨(6189/6400:ℚ),(1713/1600:ℚ)⟩,⟨(6379/6400:ℚ),(3521/3200:ℚ)⟩,⟨(6569/6400:ℚ),(113/100:ℚ)⟩]]
  powers := ![⟨![⟨(1530830511006,1620415124328),(1961956359100,2061213599402)⟩,⟨(4569828779792,4679570464318),(5168914314569,5273320913690)⟩,⟨(5162406707149,5266882920088),(5806541769749,5902983482710)⟩],![⟨(4774310712709,5053704659978),(5264564712151,5530904053638)⟩,⟨(7345496969988,7521894653578),(7710751497756,7866500518062)⟩,⟨(7706925771419,7862897678257),(8072309866067,8206384057194)⟩],⟨(12222795942460,12236570986703),(16052717980809,16095410118410)⟩⟩,⟨![⟨(4569828779792,4679570464318),(5168914314569,5273320913690)⟩,⟨(1530830511006,1620415124328),(1961956359100,2061213599402)⟩,⟨(5162406707149,5266882920088),(5806541769749,5902983482710)⟩],![⟨(7345496969988,7521894653578),(7710751497756,7866500518062)⟩,⟨(4774310712709,5053704659978),(5264564712151,5530904053638)⟩,⟨(7706925771419,7862897678257),(8072309866067,8206384057194)⟩],⟨(12222795942460,12236570986703),(16052717980809,16095410118410)⟩⟩,⟨![⟨(33779149641,40136374971),(106093245744,121763011432)⟩,⟨(33779149641,40136374971),(106093245744,121763011432)⟩,⟨(48400477970119,50845345415381),(54245979329292,57189531685461)⟩],![⟨(1062765313705,1262777411123),(1668171216282,1914556854675)⟩,⟨(1062765313705,1262777411123),(1668171216282,1914556854675)⟩,⟨(18064195257043,18976677215097),(18853319733940,19876358388800)⟩],⟨(143451808689377,145611972003709),(191023048348668,194211438383215)⟩⟩,⟨![⟨(4569828779792,4679570464318),(5168914314569,5273320913690)⟩,⟨(5162406707149,5266882920088),(5806541769749,5902983482710)⟩,⟨(1530830511006,1620415124328),(1961956359100,2061213599402)⟩],![⟨(7345496969988,7521894653578),(7710751497756,7866500518062)⟩,⟨(7706925771419,7862897678257),(8072309866067,8206384057194)⟩,⟨(4774310712709,5053704659978),(5264564712151,5530904053638)⟩],⟨(12222795942460,12236570986703),(16052717980809,16095410118410)⟩⟩,⟨![⟨(33779149641,40136374971),(106093245744,121763011432)⟩,⟨(45647074308189,47865169569395),(51265965055938,53952465747877)⟩,⟨(56155677199,65704310289),(153174561393,173852519732)⟩],![⟨(1062765313705,1262777411123),(1668171216282,1914556854675)⟩,⟨(17671762052728,18530473202577),(18458054604861,19425315757826)⟩,⟨(1298367111342,1519139645412),(1927851274924,2188103551661)⟩],⟨(130077399987493,131963669430611),(173489679506341,176290147969645)⟩⟩,⟨![⟨(43003319155628,45008953377486),(48459640471404,50909439851543)⟩,⟨(56155677199,65704310289),(153174561393,173852519732)⟩,⟨(56155677199,65704310289),(153174561393,173852519732)⟩],![⟨(17280776030048,18086735115689),(18072472409356,18986097258312)⟩,⟨(1298367111342,1519139645412),(1927851274924,2188103551661)⟩,⟨(1298367111342,1519139645412),(1927851274924,2188103551661)⟩],⟨(117745990183365,119386693681368),(157656023951638,160114892740287)⟩⟩,⟨![⟨(8952692722503,8982756513697),(12440551029450,12525738913389)⟩,⟨(9892126761703,9895378487041),(13578486023563,13708910915811)⟩,⟨(10869804202669,10898171803211),(14786010802310,14967830742998)⟩],![⟨(9573542317566,9605690966709),(10853376189359,10927695739110)⟩,⟨(9957364760968,9960637931245),(11215515918267,11323243867659)⟩,⟨(10317705924941,10344632680449),(11579615320158,11722007003680)⟩],⟨(62825690560408,63476965277087),(109064440437373,110536653822994)⟩⟩]
  eps := ![![(239/6250:ℚ),(3727/100000:ℚ),(2353/100000:ℚ)],![(239/6250:ℚ),(2353/100000:ℚ),(3727/100000:ℚ)],![(21027/100000:ℚ),(3739/100000:ℚ),(3739/100000:ℚ)],![(2353/100000:ℚ),(239/6250:ℚ),(3727/100000:ℚ)],![(951/25000:ℚ),(393/2000:ℚ),(1891/50000:ℚ)],![(1933/50000:ℚ),(1933/50000:ℚ),(18479/100000:ℚ)],![(2893/50000:ℚ),(5703/100000:ℚ),(703/12500:ℚ)]]

private def path97_5 : TransverseBlockModel where
  bounds := ![![⟨(-1957/3200:ℚ),(-9/16:ℚ)⟩,⟨(313/400:ℚ),(2619/3200:ℚ)⟩,⟨(1309/1600:ℚ),(683/800:ℚ)⟩],![⟨(313/400:ℚ),(2619/3200:ℚ)⟩,⟨(-1957/3200:ℚ),(-9/16:ℚ)⟩,⟨(1309/1600:ℚ),(683/800:ℚ)⟩],![⟨(547/3200:ℚ),(409/1600:ℚ)⟩,⟨(547/3200:ℚ),(409/1600:ℚ)⟩,⟨(1309/800:ℚ),(683/400:ℚ)⟩],![⟨(313/400:ℚ),(2619/3200:ℚ)⟩,⟨(1309/1600:ℚ),(683/800:ℚ)⟩,⟨(-1957/3200:ℚ),(-9/16:ℚ)⟩],![⟨(547/3200:ℚ),(409/1600:ℚ)⟩,⟨(2561/1600:ℚ),(107/64:ℚ)⟩,⟨(661/3200:ℚ),(233/800:ℚ)⟩],![⟨(313/200:ℚ),(2619/1600:ℚ)⟩,⟨(661/3200:ℚ),(233/800:ℚ)⟩,⟨(661/3200:ℚ),(233/800:ℚ)⟩],![⟨(3051/3200:ℚ),(859/800:ℚ)⟩,⟨(633/640:ℚ),(71/64:ℚ)⟩,⟨(3279/3200:ℚ),(229/200:ℚ)⟩]]
  powers := ![⟨![⟨(1497629335381,1586324697093),(1973580276271,2073054460680)⟩,⟨(4451417640392,4561943559810),(5162406707149,5266882920088)⟩,⟨(5155904812186,5260450332227),(5934598808816,6029180604874)⟩],![⟨(4733248269850,5013569413031),(5276829981815,5542797556079)⟩,⟨(7269920306044,7450427886062),(7706925771419,7862897678257)⟩,⟨(7703100483284,7859295113573),(8141978133767,8271739713303)⟩],⟨(11934641917164,11946492705690),(16322940623977,16367884649046)⟩⟩,⟨![⟨(4451417640392,4561943559810),(5162406707149,5266882920088)⟩,⟨(1497629335381,1586324697093),(1973580276271,2073054460680)⟩,⟨(5155904812186,5260450332227),(5934598808816,6029180604874)⟩],![⟨(7269920306044,7450427886062),(7706925771419,7862897678257)⟩,⟨(4733248269850,5013569413031),(5276829981815,5542797556079)⟩,⟨(7703100483284,7859295113573),(8141978133767,8271739713303)⟩],⟨(11934641917164,11946492705690),(16322940623977,16367884649046)⟩⟩,⟨![⟨(29401077605,35081609793),(110940718353,127154179887)⟩,⟨(29401077605,35081609793),(110940718353,127154179887)⟩,⟨(48341365145371,50781307242103),(55405678742374,58450785351357)⟩],![⟨(1006209822212,1200617910109),(1697791374911,1945915558293)⟩,⟨(1006209822212,1200617910109),(1697791374911,1945915558293)⟩,⟨(18055918736791,18967258250863),(19003467603265,20047901785932)⟩],⟨(143112998463955,145266132189272),(198216766981961,201567038506364)⟩⟩,⟨![⟨(4451417640392,4561943559810),(5162406707149,5266882920088)⟩,⟨(5155904812186,5260450332227),(5934598808816,6029180604874)⟩,⟨(1497629335381,1586324697093),(1973580276271,2073054460680)⟩],![⟨(7269920306044,7450427886062),(7706925771419,7862897678257)⟩,⟨(7703100483284,7859295113573),(8141978133767,8271739713303)⟩,⟨(4733248269850,5013569413031),(5276829981815,5542797556079)⟩],⟨(11934641917164,11946492705690),(16322940623977,16367884649046)⟩⟩,⟨![⟨(29401077605,35081609793),(110940718353,127154179887)⟩,⟨(45053310325743,47223227533228),(51790746614443,54522097141399)⟩,⟨(54912332032,64293155254),(170638719056,193041635739)⟩],![⟨(1006209822212,1200617910109),(1697791374911,1945915558293)⟩,⟨(17585208218782,18432170309588),(18528683564743,19505852903413)⟩,⟨(1286965561321,1506821392848),(2011618931950,2275721543446)⟩],⟨(127213746418617,129042368521638),(176708557772411,179579510387604)⟩⟩,⟨![⟨(41922376501932,43842703675487),(48400477970119,50845345415381)⟩,⟨(54912332032,64293155254),(170638719056,193041635739)⟩,⟨(54912332032,64293155254),(170638719056,193041635739)⟩],![⟨(17116588513481,17900643540503),(18064195257043,18976677215097)⟩,⟨(1286965561321,1506821392848),(2011618931950,2275721543446)⟩,⟨(1286965561321,1506821392848),(2011618931950,2275721543446)⟩],⟨(112796299260081,114340473125543),(157522569859797,159978596986052)⟩⟩,⟨![⟨(8544061323424,8584897887330),(12557123508740,12646795137209)⟩,⟨(9643580917354,9654192524743),(13939615643852,14085057900952)⟩,⟨(10811665550674,10838064881207),(15423308920730,15633567965327)⟩],![⟨(9398962094504,9443884678939),(10891402605018,10969179160073)⟩,⟨(9858046374490,9868893975464),(11326456194647,11444633438266)⟩,⟨(10296976605114,10322119196476),(11764313358425,11924690959614)⟩],⟨(60294698541174,60905680352955),(114309401538845,115882954748640)⟩⟩]
  eps := ![![(877/20000:ℚ),(4257/100000:ℚ),(1411/50000:ℚ)],![(877/20000:ℚ),(1411/50000:ℚ),(4257/100000:ℚ)],![(4863/20000:ℚ),(2183/50000:ℚ),(2183/50000:ℚ)],![(1411/50000:ℚ),(877/20000:ℚ),(4257/100000:ℚ)],![(4457/100000:ℚ),(2801/12500:ℚ),(2213/50000:ℚ)],![(4537/100000:ℚ),(4537/100000:ℚ),(4167/20000:ℚ)],![(3367/50000:ℚ),(6619/100000:ℚ),(651/10000:ℚ)]]

private def path97_6 : TransverseBlockModel where
  bounds := ![![⟨(-3921/6400:ℚ),(-447/800:ℚ)⟩,⟨(621/800:ℚ),(1309/1600:ℚ)⟩,⟨(2617/3200:ℚ),(55/64:ℚ)⟩],![⟨(621/800:ℚ),(1309/1600:ℚ)⟩,⟨(-3921/6400:ℚ),(-447/800:ℚ)⟩,⟨(2617/3200:ℚ),(55/64:ℚ)⟩],![⟨(1047/6400:ℚ),(829/3200:ℚ)⟩,⟨(1047/6400:ℚ),(829/3200:ℚ)⟩,⟨(2617/1600:ℚ),(55/32:ℚ)⟩],![⟨(621/800:ℚ),(1309/1600:ℚ)⟩,⟨(2617/3200:ℚ),(55/64:ℚ)⟩,⟨(-3921/6400:ℚ),(-447/800:ℚ)⟩],![⟨(1047/6400:ℚ),(829/3200:ℚ)⟩,⟨(5101/3200:ℚ),(5367/3200:ℚ)⟩,⟨(1313/6400:ℚ),(481/1600:ℚ)⟩],![⟨(621/400:ℚ),(1309/800:ℚ)⟩,⟨(1313/6400:ℚ),(481/1600:ℚ)⟩,⟨(1313/6400:ℚ),(481/1600:ℚ)⟩],![⟨(1203/1280:ℚ),(1723/1600:ℚ)⟩,⟨(6281/6400:ℚ),(3579/3200:ℚ)⟩,⟨(6547/6400:ℚ),(29/25:ℚ)⟩]]
  powers := ![⟨![⟨(1464933360782,1552730613670),(1985252106187,2084942002709)⟩,⟨(4335161923240,4446365525585),(5155904812186,5260450332227)⟩,⟨(5149408626845,5254023147633),(6064611165774,6157220258659)⟩],![⟨(4692267870322,4973487644443),(5289101834000,5554695313474)⟩,⟨(7194524521184,7379075192664),(7703100483284,7859295113573)⟩,⟨(7699275633468,7855692824094),(8211784242979,8337181546931)⟩],⟨(11654083425041,11664098435292),(16598928338505,16646198422055)⟩⟩,⟨![⟨(4335161923240,4446365525585),(5155904812186,5260450332227)⟩,⟨(1464933360782,1552730613670),(1985252106187,2084942002709)⟩,⟨(5149408626845,5254023147633),(6064611165774,6157220258659)⟩],![⟨(7194524521184,7379075192664),(7703100483284,7859295113573)⟩,⟨(4692267870322,4973487644443),(5289101834000,5554695313474)⟩,⟨(7699275633468,7855692824094),(8211784242979,8337181546931)⟩],⟨(11654083425041,11664098435292),(16598928338505,16646198422055)⟩⟩,⟨![⟨(25434905908,30482702296),(115940460862,132707224778)⟩,⟨(25434905908,30482702296),(115940460862,132707224778)⟩,⟨(48282301974400,50717325303782),(56582310259791,59731297246827)⟩],![⟨(950378756275,1138990362230),(1727531272499,1977358716533)⟩,⟨(950378756275,1138990362230),(1727531272499,1977358716533)⟩,⟨(18047642848793,18957840365899),(19153813456537,20219784588679)⟩],⟨(142778868825290,144925074573500),(205631701371018,209150400223386)⟩⟩,⟨![⟨(4335161923240,4446365525585),(5155904812186,5260450332227)⟩,⟨(5149408626845,5254023147633),(6064611165774,6157220258659)⟩,⟨(1464933360782,1552730613670),(1985252106187,2084942002709)⟩],![⟨(7194524521184,7379075192664),(7703100483284,7859295113573)⟩,⟨(7699275633468,7855692824094),(8211784242979,8337181546931)⟩,⟨(4692267870322,4973487644443),(5289101834000,5554695313474)⟩],⟨(11654083425041,11664098435292),(16598928338505,16646198422055)⟩⟩,⟨![⟨(25434905908,30482702296),(115940460862,132707224778)⟩,⟨(44464877960406,46587310498022),(52319209591507,55095906884280)⟩,⟨(53688303630,62902978018),(189444852467,213638883632)⟩],![⟨(950378756275,1138990362230),(1727531272499,1977358716533)⟩,⟨(17498725329391,18333988253963),(18599357424654,19586466859443)⟩,⟨(1275587273760,1494519901192),(2096199542359,2363905507382)⟩],⟨(124403276028184,126175680170625),(179982992592636,182925990885503)⟩⟩,⟨![⟨(40860262119625,42697683061953),(48341365145371,50781307242103)⟩,⟨(53688303630,62902978018),(189444852467,213638883632)⟩,⟨(53688303630,62902978018),(189444852467,213638883632)⟩],![⟨(16952663070420,17714997341862),(18055918736791,18967258250863)⟩,⟨(1275587273760,1494519901192),(2096199542359,2363905507382)⟩,⟨(1275587273760,1494519901192),(2096199542359,2363905507382)⟩],⟨(108017488282747,109469643690509),(157404061347010,159857565592997)⟩⟩,⟨![⟨(8148612585842,8199325067076),(12674444772085,12768664408809)⟩,⟨(9399421043346,9417079182306),(14307294088272,14468339009935)⟩,⟨(10753741043626,10778189397971),(16079241775472,16319669692230)⟩],![⟨(9225127027710,9282539142513),(10929451161267,11010698816413)⟩,⟨(9758958366957,9777291947521),(11437577875528,11566320866454)⟩,⟨(10276254238149,10299617038493),(11949495968692,12128173076866)⟩],⟨(57867612734068,58440524482444),(119785653714873,121466484339537)⟩⟩]
  eps := ![![(99/2000:ℚ),(957/20000:ℚ),(823/25000:ℚ)],![(99/2000:ℚ),(823/25000:ℚ),(957/20000:ℚ)],![(1729/6250:ℚ),(4989/100000:ℚ),(4989/100000:ℚ)],![(823/25000:ℚ),(99/2000:ℚ),(957/20000:ℚ)],![(5111/100000:ℚ),(25137/100000:ℚ),(5069/100000:ℚ)],![(1303/25000:ℚ),(1303/25000:ℚ),(11559/50000:ℚ)],![(7687/100000:ℚ),(7533/100000:ℚ),(7389/100000:ℚ)]]

private def path97_7 : TransverseBlockModel where
  bounds := ![![⟨(-491/800:ℚ),(-111/200:ℚ)⟩,⟨(77/100:ℚ),(2617/3200:ℚ)⟩,⟨(327/400:ℚ),(173/200:ℚ)⟩],![⟨(77/100:ℚ),(2617/3200:ℚ)⟩,⟨(-491/800:ℚ),(-111/200:ℚ)⟩,⟨(327/400:ℚ),(173/200:ℚ)⟩],![⟨(5/32:ℚ),(21/80:ℚ)⟩,⟨(5/32:ℚ),(21/80:ℚ)⟩,⟨(327/200:ℚ),(173/100:ℚ)⟩],![⟨(77/100:ℚ),(2617/3200:ℚ)⟩,⟨(327/400:ℚ),(173/200:ℚ)⟩,⟨(-491/800:ℚ),(-111/200:ℚ)⟩],![⟨(5/32:ℚ),(21/80:ℚ)⟩,⟨(127/80:ℚ),(673/400:ℚ)⟩,⟨(163/800:ℚ),(31/100:ℚ)⟩],![⟨(77/50:ℚ),(2617/1600:ℚ)⟩,⟨(163/800:ℚ),(31/100:ℚ)⟩,⟨(163/800:ℚ),(31/100:ℚ)⟩],![⟨(741/800:ℚ),(27/25:ℚ)⟩,⟨(779/800:ℚ),(451/400:ℚ)⟩,⟨(817/800:ℚ),(47/40:ℚ)⟩]]
  powers := ![⟨![⟨(1432738213195,1519628905969),(1996971960275,2096876325691)⟩,⟨(4221039274687,4332816739669),(5149408626845,5254023147633)⟩,⟨(5142918148292,5247601363827),(6196595604709,6287117021225)⟩],![⟨(4651369899182,4933459641157),(5301380260478,5566597319745)⟩,⟨(7119310633645,7307837307587),(7699275633468,7855692824094)⟩,⟨(7695451222090,7852090809903),(8281727561508,8402709106518)⟩],⟨(11380944981681,11389209408286),(16880786189861,16930458607751)⟩⟩,⟨![⟨(4221039274687,4332816739669),(5149408626845,5254023147633)⟩,⟨(1432738213195,1519628905969),(1996971960275,2096876325691)⟩,⟨(5142918148292,5247601363827),(6196595604709,6287117021225)⟩],![⟨(7119310633645,7307837307587),(7699275633468,7855692824094)⟩,⟨(4651369899182,4933459641157),(5301380260478,5566597319745)⟩,⟨(7695451222090,7852090809903),(8281727561508,8402709106518)⟩],⟨(11380944981681,11389209408286),(16880786189861,16930458607751)⟩⟩,⟨![⟨(21857781781,26316254836),(121095140532,138424761776)⟩,⟨(21857781781,26316254836),(121095140532,138424761776)⟩,⟨(48223288434447,50653399572496),(57776007839621,61031232483978)⟩],![⟨(895294741792,1077913798018),(1757389794593,2008885431647)⟩,⟨(895294741792,1077913798018),(1757389794593,2008885431647)⟩,⟨(18039367593242,18948423560493),(19304356256346,20392005240396)⟩],⟨(142449179726309,144588553959269),(213273142810364,216967019488172)⟩⟩,⟨![⟨(4221039274687,4332816739669),(5149408626845,5254023147633)⟩,⟨(5142918148292,5247601363827),(6196595604709,6287117021225)⟩,⟨(1432738213195,1519628905969),(1996971960275,2096876325691)⟩],![⟨(7119310633645,7307837307587),(7699275633468,7855692824094)⟩,⟨(7695451222090,7852090809903),(8281727561508,8402709106518)⟩,⟨(4651369899182,4933459641157),(5301380260478,5566597319745)⟩],⟨(11380944981681,11389209408286),(16880786189861,16930458607751)⟩⟩,⟨![⟨(21857781781,26316254836),(121095140532,138424761776)⟩,⟨(43881750991654,45957386370623),(52851368029140,55673912244831)⟩,⟨(52483421213,61533607320),(209649383503,235698826507)⟩],![⟨(895294741792,1077913798018),(1757389794593,2008885431647)⟩,⟨(17412313618114,18235927383719),(18670076070779,19667157455525)⟩,⟨(1264232360163,1482235262293),(2181575270592,2452641274773)⟩],⟨(121645119703194,123362705628326),(183314015604568,186330655217281)⟩⟩,⟨![⟨(39816795690874,41573671372343),(48282301974400,50717325303782)⟩,⟨(52483421213,61533607320),(209649383503,235698826507)⟩,⟨(52483421213,61533607320),(209649383503,235698826507)⟩],![⟨(16789001387617,17529799026963),(18047642848793,18957840365899)⟩,⟨(1264232360163,1482235262293),(2181575270592,2452641274773)⟩,⟨(1264232360163,1482235262293),(2181575270592,2452641274773)⟩],⟨(103404962289556,104769447653831),(157301050452934,159752362156660)⟩⟩,⟨![⟨(7766102697155,7825828155575),(12792517435325,12891349805672)⟩,⟨(9159603054296,9184000658181),(14681585605934,14858830097555)⟩,⟨(10696030250565,10718544848967),(16754102695129,17026483419261)⟩],![⟨(9052044645834,9121659681482),(10967521806691,11052254634492)⟩,⟨(9660101995002,9685832732521),(11548879784020,11688304460690)⟩,⟨(10255538833392,10277126219816),(12135158131374,12332446116260)⟩],⟨(55540656911134,56077613761587),(125501752497253,127296086695847)⟩⟩]
  eps := ![![(5519/100000:ℚ),(5313/100000:ℚ),(1881/50000:ℚ)],![(5519/100000:ℚ),(1881/50000:ℚ),(5313/100000:ℚ)],![(7769/25000:ℚ),(561/10000:ℚ),(561/10000:ℚ)],![(1881/50000:ℚ),(5519/100000:ℚ),(5313/100000:ℚ)],![(2883/50000:ℚ),(13919/50000:ℚ),(357/6250:ℚ)],![(1473/25000:ℚ),(1473/25000:ℚ),(25329/100000:ℚ)],![(2161/25000:ℚ),(4223/50000:ℚ),(4131/50000:ℚ)]]

private def path97_8 : TransverseBlockModel where
  bounds := ![![⟨(-787/1280:ℚ),(-441/800:ℚ)⟩,⟨(611/800:ℚ),(327/400:ℚ)⟩,⟨(523/640:ℚ),(1393/1600:ℚ)⟩],![⟨(611/800:ℚ),(327/400:ℚ)⟩,⟨(-787/1280:ℚ),(-441/800:ℚ)⟩,⟨(523/640:ℚ),(1393/1600:ℚ)⟩],![⟨(953/6400:ℚ),(851/3200:ℚ)⟩,⟨(953/6400:ℚ),(851/3200:ℚ)⟩,⟨(523/320:ℚ),(1393/800:ℚ)⟩],![⟨(611/800:ℚ),(327/400:ℚ)⟩,⟨(523/640:ℚ),(1393/1600:ℚ)⟩,⟨(-787/1280:ℚ),(-441/800:ℚ)⟩],![⟨(953/6400:ℚ),(851/3200:ℚ)⟩,⟨(5059/3200:ℚ),(5401/3200:ℚ)⟩,⟨(259/1280:ℚ),(511/1600:ℚ)⟩],![⟨(611/400:ℚ),(327/200:ℚ)⟩,⟨(259/1280:ℚ),(511/1600:ℚ)⟩,⟨(259/1280:ℚ),(511/1600:ℚ)⟩],![⟨(5841/6400:ℚ),(1733/1600:ℚ)⟩,⟨(6183/6400:ℚ),(3637/3200:ℚ)⟩,⟨(261/256:ℚ),(119/100:ℚ)⟩]]
  powers := ![⟨![⟨(1401039527403,1487015611217),(2008739950020,2108857529862)⟩,⟨(4109027395018,4221277611660),(5142918148292,5247601363827)⟩,⟨(5136433373691,5241184978333),(6330568922662,6418885488827)⟩],![⟨(4610554745906,4893485693606),(5313665253047,5578503568834)⟩,⟨(7044279675700,7236714975750),(7695451222090,7852090809903)⟩,⟨(7691627249265,7848489071086),(8351807464157,8468321945795)⟩],⟨(11115054435675,11121650285835),(17168620843872,17220774024768)⟩⟩,⟨![⟨(4109027395018,4221277611660),(5142918148292,5247601363827)⟩,⟨(1401039527403,1487015611217),(2008739950020,2108857529862)⟩,⟨(5136433373691,5241184978333),(6330568922662,6418885488827)⟩],![⟨(7044279675700,7236714975750),(7695451222090,7852090809903)⟩,⟨(4610554745906,4893485693606),(5313665253047,5578503568834)⟩,⟨(7691627249265,7848489071086),(8351807464157,8468321945795)⟩],⟨(11115054435675,11121650285835),(17168620843872,17220774024768)⟩⟩,⟨![⟨(18647158311,22559079011),(126407435262,144309413504)⟩,⟨(18647158311,22559079011),(126407435262,144309413504)⟩,⟨(48164324502755,50589530020326),(58986905615423,62350756499460)⟩],![⟨(840982201769,1017408852188),(1787365851601,2040494827081)⟩,⟨(840982201769,1017408852188),(1787365851601,2040494827081)⟩,⟨(18031092970332,18939007834934),(19455094977435,20564562201664)⟩],⟨(142123695163191,144256329290794),(221146473325427,225022487646104)⟩⟩,⟨![⟨(4109027395018,4221277611660),(5142918148292,5247601363827)⟩,⟨(5136433373691,5241184978333),(6330568922662,6418885488827)⟩,⟨(1401039527403,1487015611217),(2008739950020,2108857529862)⟩],![⟨(7044279675700,7236714975750),(7695451222090,7852090809903)⟩,⟨(7691627249265,7848489071086),(8351807464157,8468321945795)⟩,⟨(4610554745906,4893485693606),(5313665253047,5578503568834)⟩],⟨(11115054435675,11121650285835),(17168620843872,17220774024768)⟩⟩,⟨![⟨(18647158311,22559079011),(126407435262,144309413504)⟩,⟨(43303903220540,45333423097490),(53387235978253,56256130507776)⟩,⟨(51297514348,60184872136),(231309264503,259276368931)⟩],![⟨(840982201769,1017408852188),(1787365851601,2040494827081)⟩,⟨(17325973320249,18137988049313),(18740839389953,19747924522184)⟩,⟨(1252900933342,1469967569141),(2267729202671,2541915450923)⟩],⟨(118938421161616,120602559511530),(186702675915044,189794587315631)⟩⟩,⟨![⟨(38791797187983,40470448973280),(48223288434447,50653399572496)⟩,⟨(51297514348,60184872136),(231309264503,259276368931)⟩,⟨(51297514348,60184872136),(231309264503,259276368931)⟩],![⟨(16625605176449,17345051137560),(18039367593242,18948423560493)⟩,⟨(1252900933342,1469967569141),(2267729202671,2541915450923)⟩,⟨(1252900933342,1469967569141),(2267729202671,2541915450923)⟩],⟨(98954214239132,100235219465854),(157214093963658,159663555137089)⟩⟩,⟨![⟨(7396288900461,7464197861808),(12911344115815,13014854407959)⟩,⟨(8924082967878,8954919209752),(15062554550154,15256607203222)⟩,⟨(10638532740676,10659130729914),(17448185767919,17754357992697)⟩],![⟨(8879722664971,8961251760351),(11005614490143,11093846541034)⟩,⟨(9561478532038,9594517228087),(11660360760274,11810582552583)⟩,⟨(10234830400213,10254646753801),(12321294942390,12537502996044)⟩],⟨(53310165822414,53813179555608),(131466494696601,133380858080156)⟩⟩]
  eps := ![![(1523/25000:ℚ),(5839/100000:ℚ),(4231/100000:ℚ)],![(1523/25000:ℚ),(4231/100000:ℚ),(5839/100000:ℚ)],![(34551/100000:ℚ),(3113/50000:ℚ),(3113/50000:ℚ)],![(4231/100000:ℚ),(1523/25000:ℚ),(5839/100000:ℚ)],![(3211/50000:ℚ),(30509/100000:ℚ),(3177/50000:ℚ)],![(263/4000:ℚ),(263/4000:ℚ),(27473/100000:ℚ)],![(1921/20000:ℚ),(9357/100000:ℚ),(9129/100000:ℚ)]]

private def path97_9 : TransverseBlockModel where
  bounds := ![![⟨(-1971/3200:ℚ),(-219/400:ℚ)⟩,⟨(303/400:ℚ),(523/640:ℚ)⟩,⟨(1307/1600:ℚ),(701/800:ℚ)⟩],![⟨(303/400:ℚ),(523/640:ℚ)⟩,⟨(-1971/3200:ℚ),(-219/400:ℚ)⟩,⟨(1307/1600:ℚ),(701/800:ℚ)⟩],![⟨(453/3200:ℚ),(431/1600:ℚ)⟩,⟨(453/3200:ℚ),(431/1600:ℚ)⟩,⟨(1307/800:ℚ),(701/400:ℚ)⟩],![⟨(303/400:ℚ),(523/640:ℚ)⟩,⟨(1307/1600:ℚ),(701/800:ℚ)⟩,⟨(-1971/3200:ℚ),(-219/400:ℚ)⟩],![⟨(453/3200:ℚ),(431/1600:ℚ)⟩,⟨(2519/1600:ℚ),(2709/1600:ℚ)⟩,⟨(643/3200:ℚ),(263/800:ℚ)⟩],![⟨(303/200:ℚ),(523/320:ℚ)⟩,⟨(643/3200:ℚ),(263/800:ℚ)⟩,⟨(643/3200:ℚ),(263/800:ℚ)⟩],![⟨(2877/3200:ℚ),(869/800:ℚ)⟩,⟨(3067/3200:ℚ),(1833/1600:ℚ)⟩,⟨(3257/3200:ℚ),(241/200:ℚ)⟩]]
  powers := ![⟨![⟨(1369832947030,1454886771997),(2020556186969,2120885715497)⟩,⟨(3999104038752,4111728582935),(5136433373691,5241184978333)⟩,⟨(5129954300209,5234773988676),(6466547949473,6552540276717)⟩],![⟨(4569822804467,4853566095774),(5325956803526,5590414054700)⟩,⟨(6969432693967,7165708953039),(7691627249265,7848489071086)⟩,⟨(7687803715112,7844887607725),(8422023332600,8534019623686)⟩],⟨(10856242926443,10861249113344),(17462540582301,17517255156411)⟩⟩,⟨![⟨(3999104038752,4111728582935),(5136433373691,5241184978333)⟩,⟨(1369832947030,1454886771997),(2020556186969,2120885715497)⟩,⟨(5129954300209,5234773988676),(6466547949473,6552540276717)⟩],![⟨(6969432693967,7165708953039),(7691627249265,7848489071086)⟩,⟨(4569822804467,4853566095774),(5325956803526,5590414054700)⟩,⟨(7687803715112,7844887607725),(8422023332600,8534019623686)⟩],⟨(10856242926443,10861249113344),(17462540582301,17517255156411)⟩⟩,⟨![⟨(15780804446,19188203506),(131880033491,150363809463)⟩,⟨(15780804446,19188203506),(131880033491,150363809463)⟩,⟨(48105410156568,50525716619354),(60215137895321,63690035052986)⟩],![⟨(787467594237,957497984424),(1817458377921,2072186046702)⟩,⟨(787467594237,957497984424),(1817458377921,2072186046702)⟩,⟨(18022818980255,18929593189511),(19606028606476,20737453949988)⟩],⟨(141802183235882,143928163714814),(229257166618091,233322492448046)⟩⟩,⟨![⟨(3999104038752,4111728582935),(5136433373691,5241184978333)⟩,⟨(5129954300209,5234773988676),(6466547949473,6552540276717)⟩,⟨(1369832947030,1454886771997),(2020556186969,2120885715497)⟩],![⟨(6969432693967,7165708953039),(7691627249265,7848489071086)⟩,⟨(7687803715112,7844887607725),(8422023332600,8534019623686)⟩,⟨(4569822804467,4853566095774),(5325956803526,5590414054700)⟩],⟨(10856242926443,10861249113344),(17462540582301,17517255156411)⟩⟩,⟨![⟨(15780804446,19188203506),(131880033491,150363809463)⟩,⟨(42731308469774,44715388664808),(53926827498629,56842578974225)⟩,⟨(50130412955,58856601677),(254481966988,284426748647)⟩],![⟨(787467594237,957497984424),(1817458377921,2072186046702)⟩,⟨(17239704672849,18040170603676),(18811647269650,19828767890854)⟩,⟨(1241593107439,1457716915886),(2354645272787,2631715351284)⟩],⟨(116282336839067,117894369682316),(190150040288713,193318889491785)⟩⟩,⟨![⟨(37785086875281,39387796765571),(48164324502755,50589530020326)⟩,⟨(50130412955,58856601677),(254481966988,284426748647)⟩,⟨(50130412955,58856601677),(254481966988,284426748647)⟩],![⟨(16462476173481,17160756250726),(18031092970332,18939007834934)⟩,⟨(1241593107439,1457716915886),(2354645272787,2631715351284)⟩,⟨(1241593107439,1457716915886),(2354645272787,2631715351284)⟩],⟨(94660824021242,95862384690250),(157143753554127,159591718007485)⟩⟩,⟨![⟨(7038929505388,7114225508211),(13030927432427,13139181298509)⟩,⟨(8692816905391,8729797153712),(15450265377784,15661746549926)⟩,⟨(10581248083286,10599946536787),(18161785833918,18503643597437)⟩],![⟨(8708168996180,8801320989932),(11043729160739,11135474463122)⟩,⟨(9463089268611,9503346344636),(11772019661103,11933153496384)⟩,⟨(10214128948014,10232178653841),(12507901609075,12743336786514)⟩],⟨(51172582968523,51643566146283),(137688922748033,139730151543976)⟩⟩]
  eps := ![![(6669/100000:ℚ),(1273/20000:ℚ),(2351/50000:ℚ)],![(6669/100000:ℚ),(2351/50000:ℚ),(1273/20000:ℚ)],![(38093/100000:ℚ),(171/2500:ℚ),(171/2500:ℚ)],![(2351/50000:ℚ),(6669/100000:ℚ),(1273/20000:ℚ)],![(7079/100000:ℚ),(1036/3125:ℚ),(1749/25000:ℚ)],![(7263/100000:ℚ),(7263/100000:ℚ),(29553/100000:ℚ)],![(1057/10000:ℚ),(10267/100000:ℚ),(999/10000:ℚ)]]

private def path97_10 : TransverseBlockModel where
  bounds := ![![⟨(-3949/6400:ℚ),(-87/160:ℚ)⟩,⟨(601/800:ℚ),(1307/1600:ℚ)⟩,⟨(2613/3200:ℚ),(1411/1600:ℚ)⟩],![⟨(601/800:ℚ),(1307/1600:ℚ)⟩,⟨(-3949/6400:ℚ),(-87/160:ℚ)⟩,⟨(2613/3200:ℚ),(1411/1600:ℚ)⟩],![⟨(859/6400:ℚ),(873/3200:ℚ)⟩,⟨(859/6400:ℚ),(873/3200:ℚ)⟩,⟨(2613/1600:ℚ),(1411/800:ℚ)⟩],![⟨(601/800:ℚ),(1307/1600:ℚ)⟩,⟨(2613/3200:ℚ),(1411/1600:ℚ)⟩,⟨(-3949/6400:ℚ),(-87/160:ℚ)⟩],![⟨(859/6400:ℚ),(873/3200:ℚ)⟩,⟨(5017/3200:ℚ),(1087/640:ℚ)⟩,⟨(1277/6400:ℚ),(541/1600:ℚ)⟩],![⟨(601/400:ℚ),(1307/800:ℚ)⟩,⟨(1277/6400:ℚ),(541/1600:ℚ)⟩,⟨(1277/6400:ℚ),(541/1600:ℚ)⟩],![⟨(5667/6400:ℚ),(1743/1600:ℚ)⟩,⟨(1217/1280:ℚ),(739/640:ℚ)⟩,⟨(6503/6400:ℚ),(61/50:ℚ)⟩]]
  powers := ![⟨![⟨(1339114124583,1423238436272),(2032420782726,2132960982902)⟩,⟨(3891247014953,4004150126855),(5129954300209,5234773988676)⟩,⟨(5123480925011,5228368392379),(6604549547636,6688096019046)⟩],![⟨(4529174473424,4813701145269),(5338254903764,5602328771325)⟩,⟨(6894770749722,7094820006553),(7687803715112,7844887607725)⟩,⟨(7683980619748,7841286419905),(8492374555268,8599801704214)⟩],⟨(10604344842176,10607837276455),(17762655318387,17820014166962)⟩⟩,⟨![⟨(3891247014953,4004150126855),(5129954300209,5234773988676)⟩,⟨(1339114124583,1423238436272),(2032420782726,2132960982902)⟩,⟨(5123480925011,5228368392379),(6604549547636,6688096019046)⟩],![⟨(6894770749722,7094820006553),(7687803715112,7844887607725)⟩,⟨(4529174473424,4813701145269),(5338254903764,5602328771325)⟩,⟨(7683980619748,7841286419905),(8492374555268,8599801704214)⟩],⟨(10604344842176,10607837276455),(17762655318387,17820014166962)⟩⟩,⟨![⟨(13236815833,16180882625),(137515634107,156590585960)⟩,⟨(13236815833,16180882625),(137515634107,156590585960)⟩,⟨(48046545373135,50461959341669),(61460839161106,65049234225869)⟩],![⟨(734779695597,898205743547),(1847666331114,2103958254069)⟩,⟨(734779695597,898205743547),(1847666331114,2103958254069)⟩,⟨(18014545623207,18920179624513),(19757156141859,20910678979507)⟩],⟨(141484416218215,143603824651593),(237610789015784,241872819068347)⟩⟩,⟨![⟨(3891247014953,4004150126855),(5129954300209,5234773988676)⟩,⟨(5123480925011,5228368392379),(6604549547636,6688096019046)⟩,⟨(1339114124583,1423238436272),(2032420782726,2132960982902)⟩],![⟨(6894770749722,7094820006553),(7687803715112,7844887607725)⟩,⟨(7683980619748,7841286419905),(8492374555268,8599801704214)⟩,⟨(4529174473424,4813701145269),(5338254903764,5602328771325)⟩],⟨(10604344842176,10607837276455),(17762655318387,17820014166962)⟩⟩,⟨![⟨(13236815833,16180882625),(137515634107,156590585960)⟩,⟨(42163940583784,44103251098604),(54470156658909,57433274961628)⟩,⟨(48981947311,57548625390),(279225470937,311205528721)⟩],![⟨(734779695597,898205743547),(1847666331114,2103958254069)⟩,⟨(17153507914745,17942475402238),(18882499597982,19909687393867)⟩,⟨(1230308997954,1445483397867),(2442308197671,2722028944562)⟩],⟨(113676035778109,115237277130023),(193657193339601,196904682638498)⟩⟩,⟨![⟨(36796485311025,38325496187254),(48105410156568,50525716619354)⟩,⟨(48981947311,57548625390),(279225470937,311205528721)⟩,⟨(48981947311,57548625390),(279225470937,311205528721)⟩],![⟨(16299616141051,16976916979635),(18022818980255,18929593189511)⟩,⟨(1230308997954,1445483397867),(2442308197671,2722028944562)⟩,⟨(1230308997954,1445483397867),(2442308197671,2722028944562)⟩],⟨(90520457470649,91646458948194),(157090595945845,159537429418595)⟩⟩,⟨![⟨(6693783899191,6775703037970),(13151270005545,13264333562827)⟩,⟨(8465761092334,8508596866431),(15844782648550,16074324543210)⟩,⟨(10524175847872,10540991765814),(18895198477468,19274691745173)⟩],![⟨(8537391753428,8641873133525),(11081865767864,11177138328196)⟩,⟨(9364935512775,9412321005666),(11883855359610,12056015668504)⟩,⟨(10193434486224,10209721933369),(12694973446296,12949940704900)⟩],⟨(49124458388590,49565228396615),(144178329084991,146353581585935)⟩⟩]
  eps := ![![(7249/100000:ℚ),(6889/100000:ℚ),(1293/25000:ℚ)],![(7249/100000:ℚ),(1293/25000:ℚ),(6889/100000:ℚ)],![(20851/50000:ℚ),(149/2000:ℚ),(149/2000:ℚ)],![(1293/25000:ℚ),(7249/100000:ℚ),(6889/100000:ℚ)],![(7737/100000:ℚ),(17883/50000:ℚ),(7637/100000:ℚ)],![(3977/50000:ℚ),(3977/50000:ℚ),(31571/100000:ℚ)],![(11539/100000:ℚ),(1397/12500:ℚ),(2169/20000:ℚ)]]

private def path97_11 : TransverseBlockModel where
  bounds := ![![⟨(-989/1600:ℚ),(-27/50:ℚ)⟩,⟨(149/200:ℚ),(2613/3200:ℚ)⟩,⟨(653/800:ℚ),(71/80:ℚ)⟩],![⟨(149/200:ℚ),(2613/3200:ℚ)⟩,⟨(-989/1600:ℚ),(-27/50:ℚ)⟩,⟨(653/800:ℚ),(71/80:ℚ)⟩],![⟨(203/1600:ℚ),(221/800:ℚ)⟩,⟨(203/1600:ℚ),(221/800:ℚ)⟩,⟨(653/400:ℚ),(71/40:ℚ)⟩],![⟨(149/200:ℚ),(2613/3200:ℚ)⟩,⟨(653/800:ℚ),(71/80:ℚ)⟩,⟨(-989/1600:ℚ),(-27/50:ℚ)⟩],![⟨(203/1600:ℚ),(221/800:ℚ)⟩,⟨(1249/800:ℚ),(1363/800:ℚ)⟩,⟨(317/1600:ℚ),(139/400:ℚ)⟩],![⟨(149/100:ℚ),(2613/1600:ℚ)⟩,⟨(317/1600:ℚ),(139/400:ℚ)⟩,⟨(317/1600:ℚ),(139/400:ℚ)⟩],![⟨(279/320:ℚ),(437/400:ℚ)⟩,⟨(1509/1600:ℚ),(931/800:ℚ)⟩,⟨(1623/1600:ℚ),(247/200:ℚ)⟩]]
  powers := ![⟨![⟨(1308878721489,1392066657414),(2044333848956,2145083432423)⟩,⟨(3785434187550,3898522748978),(5123480925011,5228368392379)⟩,⟨(5117013245263,5221968186966),(6744590612148,6825567368763)⟩],![⟨(4488610156001,4773891143391),(5350559545629,5614247712708)⟩,⟨(6820294919238,7024048914873),(7683980619748,7841286419905)⟩,⟨(7680157963291,7837685507712),(8562860527227,8665667756413)⟩],⟨(10359197777935,10361249457216),(18069076612419,18129164918037)⟩⟩,⟨![⟨(3785434187550,3898522748978),(5123480925011,5228368392379)⟩,⟨(1308878721489,1392066657414),(2044333848956,2145083432423)⟩,⟨(5117013245263,5221968186966),(6744590612148,6825567368763)⟩],![⟨(6820294919238,7024048914873),(7683980619748,7841286419905)⟩,⟨(4488610156001,4773891143391),(5350559545629,5614247712708)⟩,⟨(7680157963291,7837685507712),(8562860527227,8665667756413)⟩],⟨(10359197777935,10361249457216),(18069076612419,18129164918037)⟩⟩,⟨![⟨(10993626607,13514605624),(143316946347,162992386040)⟩,⟨(10993626607,13514605624),(143316946347,162992386040)⟩,⟨(47987730129701,50398258159361),(62724144067336,66428520419577)⟩],![⟨(682949940982,839559086456),(1877988691116,2135810631738)⟩,⟨(682949940982,839559086456),(1877988691116,2135810631738)⟩,⟨(18006272899380,18910767140230),(19908476593480,21084235800700)⟩],⟨(141170170638623,143283083876764),(246213000424129,250679351126866)⟩⟩,⟨![⟨(3785434187550,3898522748978),(5123480925011,5228368392379)⟩,⟨(5117013245263,5221968186966),(6744590612148,6825567368763)⟩,⟨(1308878721489,1392066657414),(2044333848956,2145083432423)⟩],![⟨(6820294919238,7024048914873),(7683980619748,7841286419905)⟩,⟨(7680157963291,7837685507712),(8562860527227,8665667756413)⟩,⟨(4488610156001,4773891143391),(5350559545629,5614247712708)⟩],⟨(10359197777935,10361249457216),(18069076612419,18129164918037)⟩⟩,⟨![⟨(10993626607,13514605624),(143316946347,162992386040)⟩,⟨(41601773428797,43496978464865),(55017237536561,58028235803745)⟩,⟨(47851948046,56260772963),(305598254587,339668590102)⟩],![⟨(682949940982,839559086456),(1877988691116,2135810631738)⟩,⟨(17067383286568,17844902802957),(18953396263689,19990682864446)⟩,⟨(1219048721768,1433267111628),(2530703417739,2812844801828)⟩],⟨(111118699520648,112630435856403),(197225237725850,200553106436364)⟩⟩,⟨![⟨(35825813349343,37283329216708),(48046545373135,50461959341669)⟩,⟨(47851948046,56260772963),(305598254587,339668590102)⟩,⟨(47851948046,56260772963),(305598254587,339668590102)⟩],![⟨(16137026867862,16793535974375),(18014545623207,18920179624513)⟩,⟨(1219048721768,1433267111628),(2530703417739,2812844801828)⟩,⟨(1219048721768,1433267111628),(2530703417739,2812844801828)⟩],⟨(86528865384164,87583046866225),(157055193079644,159501273378646)⟩⟩,⟨![⟨(6360612558126,6448423022524),(13272374457059,13390314289084)⟩,⟨(8242871858984,8291280784345),(16246171024401,16494417770158)⟩,⟨(10467315604053,10482265913478),(19648720019753,20067855262800)⟩],![⟨(8367399261985,8482914113468),(11120024261160,11218838064050)⟩,⟨(9267018590467,9321442148050),(11995866744831,12179167467043)⟩,⟨(10172747024301,10187276605855),(12882505872742,13157308110476)⟩],⟨(47162446463558,47574729432844),(150944260541116,153261028841566)⟩⟩]
  eps := ![![(3917/50000:ℚ),(7411/100000:ℚ),(5643/100000:ℚ)],![(3917/50000:ℚ),(5643/100000:ℚ),(7411/100000:ℚ)],![(22691/50000:ℚ),(8057/100000:ℚ),(8057/100000:ℚ)],![(5643/100000:ℚ),(3917/50000:ℚ),(7411/100000:ℚ)],![(1679/20000:ℚ),(767/2000:ℚ),(8277/100000:ℚ)],![(173/2000:ℚ),(173/2000:ℚ),(3353/10000:ℚ)],![(391/3125:ℚ),(6041/50000:ℚ),(5847/50000:ℚ)]]

private def path97_12 : TransverseBlockModel where
  bounds := ![![⟨(-3963/6400:ℚ),(-429/800:ℚ)⟩,⟨(591/800:ℚ),(653/800:ℚ)⟩,⟨(2611/3200:ℚ),(1429/1600:ℚ)⟩],![⟨(591/800:ℚ),(653/800:ℚ)⟩,⟨(-3963/6400:ℚ),(-429/800:ℚ)⟩,⟨(2611/3200:ℚ),(1429/1600:ℚ)⟩],![⟨(153/1280:ℚ),(179/640:ℚ)⟩,⟨(153/1280:ℚ),(179/640:ℚ)⟩,⟨(2611/1600:ℚ),(1429/800:ℚ)⟩],![⟨(591/800:ℚ),(653/800:ℚ)⟩,⟨(2611/3200:ℚ),(1429/1600:ℚ)⟩,⟨(-3963/6400:ℚ),(-429/800:ℚ)⟩],![⟨(153/1280:ℚ),(179/640:ℚ)⟩,⟨(199/128:ℚ),(5469/3200:ℚ)⟩,⟨(1259/6400:ℚ),(571/1600:ℚ)⟩],![⟨(591/400:ℚ),(653/400:ℚ)⟩,⟨(1259/6400:ℚ),(571/1600:ℚ)⟩,⟨(1259/6400:ℚ),(571/1600:ℚ)⟩],![⟨(5493/6400:ℚ),(1753/1600:ℚ)⟩,⟨(5987/6400:ℚ),(3753/3200:ℚ)⟩,⟨(6481/6400:ℚ),(5/4:ℚ)⟩]]
  powers := ![⟨![⟨(1279122408145,1361367494234),(2056295497384,2157253164440)⟩,⟨(3681643475648,3794826987272),(5117013245263,5221968186966)⟩,⟨(5110551258133,5215573369962),(6886688070371,6964968997523)⟩],![⟨(4448130260180,4734136395202),(5362870721018,5626170872867)⟩,⟨(6746006294115,6953396468326),(7680157963291,7837685507712)⟩,⟨(7676335745858,7834084871228),(8633480650070,8731617354234)⟩],⟨(10120642493882,10121323590402),(18381917687323,18444822984950)⟩⟩,⟨![⟨(3681643475648,3794826987272),(5117013245263,5221968186966)⟩,⟨(1279122408145,1361367494234),(2056295497384,2157253164440)⟩,⟨(5110551258133,5215573369962),(6886688070371,6964968997523)⟩],![⟨(6746006294115,6953396468326),(7680157963291,7837685507712)⟩,⟨(4448130260180,4734136395202),(5362870721018,5626170872867)⟩,⟨(7676335745858,7834084871228),(8633480650070,8731617354234)⟩],⟨(10120642493882,10121323590402),(18381917687323,18444822984950)⟩⟩,⟨![⟨(9030022278,11167106958),(149286689711,169571859417)⟩,⟨(9030022278,11167106958),(149286689711,169571859417)⟩,⟨(47928964403519,50334613044522),(64005187440463,67828060354303)⟩],![⟨(632012837093,781587766980),(1908424459483,2167742380598)⟩,⟨(632012837093,781587766980),(1908424459483,2167742380598)⟩,⟨(17998000808969,18901355736951),(20059988982540,21258122940115)⟩],⟨(140859227372976,142965717615550),(255069555283073,259748071714941)⟩⟩,⟨![⟨(3681643475648,3794826987272),(5117013245263,5221968186966)⟩,⟨(5110551258133,5215573369962),(6886688070371,6964968997523)⟩,⟨(1279122408145,1361367494234),(2056295497384,2157253164440)⟩],![⟨(6746006294115,6953396468326),(7680157963291,7837685507712)⟩,⟨(7676335745858,7834084871228),(8633480650070,8731617354234)⟩,⟨(4448130260180,4734136395202),(5362870721018,5626170872867)⟩],⟨(10120642493882,10121323590402),(18381917687323,18444822984950)⟩⟩,⟨![⟨(9030022278,11167106958),(149286689711,169571859417)⟩,⟨(41044780892909,42896538869653),(55568084217866,58627478850612)⟩,⟨(46740246149,54992874321),(333659284719,369872124540)⟩],![⟨(632012837093,781587766980),(1908424459483,2167742380598)⟩,⟨(16981331030767,17747453166345),(19024337156137,20071754136700)⟩,⟨(1207812397172,1421068154949),(2619817044130,2904152050874)⟩],⟨(108609522003796,110073012764342),(200855294347256,204265319563077)⟩⟩,⟨![⟨(34872892142202,36261078375786),(47987730129701,50398258159361)⟩,⟨(46740246149,54992874321),(333659284719,369872124540)⟩,⟨(46740246149,54992874321),(333659284719,369872124540)⟩],![⟨(15974710169611,16610615922785),(18006272899380,18910767140230)⟩,⟨(1207812397172,1421068154949),(2619817044130,2904152050874)⟩,⟨(1207812397172,1421068154949),(2619817044130,2904152050874)⟩],⟨(82681882541018,83667841027913),(157038122302908,159483839448198)⟩⟩,⟨![⟨(6039177059137,6132178669266),(13394243410367,13517126568111)⟩,⟨(8024105640991,8077811404338),(16654495268869,16922102998395)⟩,⟨(10410666921595,10423768476520),(20422647511547,20883488281079)⟩],![⟨(8198200067294,8324450018065),(11158204590530,11260573598829)⟩,⟨(9169339845903,9230710722341),(12108052721387,12302607311331)⟩,⟨(10152066571732,10164842684809),(13070494407389,13365432499891)⟩],⟨(45283303735181,45668738344095),(157996522780082,160462644804589)⟩⟩]
  eps := ![![(4211/50000:ℚ),(7933/100000:ℚ),(3057/50000:ℚ)],![(4211/50000:ℚ),(3057/50000:ℚ),(7933/100000:ℚ)],![(24567/50000:ℚ),(8661/100000:ℚ),(8661/100000:ℚ)],![(3057/50000:ℚ),(4211/50000:ℚ),(7933/100000:ℚ)],![(1811/20000:ℚ),(8181/20000:ℚ),(8917/100000:ℚ)],![(187/2000:ℚ),(187/2000:ℚ),(4429/12500:ℚ)],![(1349/10000:ℚ),(3247/25000:ℚ),(6269/50000:ℚ)]]

private def path97_13 : TransverseBlockModel where
  bounds := ![![⟨(-397/640:ℚ),(-213/400:ℚ)⟩,⟨(293/400:ℚ),(2611/3200:ℚ)⟩,⟨(261/320:ℚ),(719/800:ℚ)⟩],![⟨(293/400:ℚ),(2611/3200:ℚ)⟩,⟨(-397/640:ℚ),(-213/400:ℚ)⟩,⟨(261/320:ℚ),(719/800:ℚ)⟩],![⟨(359/3200:ℚ),(453/1600:ℚ)⟩,⟨(359/3200:ℚ),(453/1600:ℚ)⟩,⟨(261/160:ℚ),(719/400:ℚ)⟩],![⟨(293/400:ℚ),(2611/3200:ℚ)⟩,⟨(261/320:ℚ),(719/800:ℚ)⟩,⟨(-397/640:ℚ),(-213/400:ℚ)⟩],![⟨(359/3200:ℚ),(453/1600:ℚ)⟩,⟨(2477/1600:ℚ),(2743/1600:ℚ)⟩,⟨(25/128:ℚ),(293/800:ℚ)⟩],![⟨(293/200:ℚ),(2611/1600:ℚ)⟩,⟨(25/128:ℚ),(293/800:ℚ)⟩,⟨(25/128:ℚ),(293/800:ℚ)⟩],![⟨(2703/3200:ℚ),(879/800:ℚ)⟩,⟨(2969/3200:ℚ),(1891/1600:ℚ)⟩,⟨(647/640:ℚ),(253/200:ℚ)⟩]]
  powers := ![⟨![⟨(1249840863960,1331137011017),(2068305839793,2169470279367)⟩,⟨(3579852853858,3693043412331),(5110551258133,5215573369962)⟩,⟨(5104094960787,5209183938892),(7030858881878,7106315595592)⟩],![⟨(4407735198786,4694437209603),(5375188421850,5638098245839)⟩,⟨(6671905981635,6882863469264),(7676335745858,7834084871228)⟩,⟨(7672513967566,7830484510539),(8704234331801,8797650076463)⟩],⟨(9887900819987,9888522873639),(18701293444256,18767105673100)⟩⟩,⟨![⟨(3579852853858,3693043412331),(5110551258133,5215573369962)⟩,⟨(1249840863960,1331137011017),(2068305839793,2169470279367)⟩,⟨(5104094960787,5209183938892),(7030858881878,7106315595592)⟩],![⟨(6671905981635,6882863469264),(7676335745858,7834084871228)⟩,⟨(4407735198786,4694437209603),(5375188421850,5638098245839)⟩,⟨(7672513967566,7830484510539),(8704234331801,8797650076463)⟩],⟨(9887900819987,9888522873639),(18701293444256,18767105673100)⟩⟩,⟨![⟨(7325153870,9116377591),(155427593871,176331662409)⟩,⟨(7325153870,9116377591),(155427593871,176331662409)⟩,⟨(47870248171838,50271023969251),(65304104277953,69248021067545)⟩],![⟨(582006468298,724324815246),(1938972658673,2199752719239)⟩,⟨(582006468298,724324815246),(1938972658673,2199752719239)⟩,⟨(17989729352167,18891945414966),(20211692341341,21432338940090)⟩],⟨(140551371750714,142651506650589),(264186303526506,269085064425319)⟩⟩,⟨![⟨(3579852853858,3693043412331),(5110551258133,5215573369962)⟩,⟨(5104094960787,5209183938892),(7030858881878,7106315595592)⟩,⟨(1249840863960,1331137011017),(2068305839793,2169470279367)⟩],![⟨(6671905981635,6882863469264),(7676335745858,7834084871228)⟩,⟨(7672513967566,7830484510539),(8704234331801,8797650076463)⟩,⟨(4407735198786,4694437209603),(5375188421850,5638098245839)⟩],⟨(9887900819987,9888522873639),(18701293444256,18767105673100)⟩⟩,⟨![⟨(7325153870,9116377591),(155427593871,176331662409)⟩,⟨(40492936886158,42301900459222),(56122710797890,59231021468498)⟩,⟨(45646672968,53744759632),(363468007392,401872627862)⟩],![⟨(582006468298,724324815246),(1938972658673,2199752719239)⟩,⟨(16895351391634,17650126855502),(19095322165312,20152901045616)⟩,⟨(1196600143894,1408886626864),(2709635810922,2995940335130)⟩],⟨(106147709459589,107564187550547),(204548502545667,208042499905711)⟩⟩,⟨![⟨(33937543141403,35258526733010),(47928964403519,50334613044522)⟩,⟨(45646672968,53744759632),(363468007392,401872627862)⟩,⟨(45646672968,53744759632),(363468007392,401872627862)⟩],![⟨(15812667889621,16428159551311),(17998000808969,18901355736951)⟩,⟨(1196600143894,1408886626864),(2709635810922,2995940335130)⟩,⟨(1196600143894,1408886626864),(2709635810922,2995940335130)⟩],⟨(78975426726412,79896620929206),(157039966571383,159485722950049)⟩⟩,⟨![⟨(5729240091837,5826763829466),(13516879490365,13644773493390)⟩,⟨(7809418979972,7868151284136),(17069820246429,17357457175104)⟩,⟨(10354229370407,10365498951933),(21217278726109,21721946223532)⟩],![⟨(8029802944374,8166487108941),(11196406706133,11302344861028)⟩,⟨(9071900641979,9140127693083),(12220412209147,12426333641491)⟩,⟨(10131393138033,10142420183779),(13258934666130,13574307502715)⟩],⟨(43483886740592,43844027899579),(165345184753242,167968856579538)⟩⟩]
  eps := ![![(1803/20000:ℚ),(8453/100000:ℚ),(1317/20000:ℚ)],![(1803/20000:ℚ),(1317/20000:ℚ),(8453/100000:ℚ)],![(52959/100000:ℚ),(9261/100000:ℚ),(9261/100000:ℚ)],![(1317/20000:ℚ),(1803/20000:ℚ),(8453/100000:ℚ)],![(2429/25000:ℚ),(43431/100000:ℚ),(2389/25000:ℚ)],![(2011/20000:ℚ),(2011/20000:ℚ),(37281/100000:ℚ)],![(1809/12500:ℚ),(13891/100000:ℚ),(107/800:ℚ)]]

private def path97_14 : TransverseBlockModel where
  bounds := ![![⟨(-3977/6400:ℚ),(-423/800:ℚ)⟩,⟨(581/800:ℚ),(261/320:ℚ)⟩,⟨(2609/3200:ℚ),(1447/1600:ℚ)⟩],![⟨(581/800:ℚ),(261/320:ℚ)⟩,⟨(-3977/6400:ℚ),(-423/800:ℚ)⟩,⟨(2609/3200:ℚ),(1447/1600:ℚ)⟩],![⟨(671/6400:ℚ),(917/3200:ℚ)⟩,⟨(671/6400:ℚ),(917/3200:ℚ)⟩,⟨(2609/1600:ℚ),(1447/800:ℚ)⟩],![⟨(581/800:ℚ),(261/320:ℚ)⟩,⟨(2609/3200:ℚ),(1447/1600:ℚ)⟩,⟨(-3977/6400:ℚ),(-423/800:ℚ)⟩],![⟨(671/6400:ℚ),(917/3200:ℚ)⟩,⟨(4933/3200:ℚ),(5503/3200:ℚ)⟩,⟨(1241/6400:ℚ),(601/1600:ℚ)⟩],![⟨(581/400:ℚ),(261/160:ℚ)⟩,⟨(1241/6400:ℚ),(601/1600:ℚ)⟩,⟨(1241/6400:ℚ),(601/1600:ℚ)⟩],![⟨(5319/6400:ℚ),(1763/1600:ℚ)⟩,⟨(5889/6400:ℚ),(3811/3200:ℚ)⟩,⟨(6459/6400:ℚ),(32/25:ℚ)⟩]]
  powers := ![⟨![⟨(1221029777394,1301371277543),(2080364988025,2181734877656)⟩,⟨(3480040352624,3593152627600),(5104094960787,5209183938892)⟩,⟨(5097644350391,5202799891279),(7177120038323,7249621871750)⟩],![⟨(4367425389584,4654793899407),(5387512640069,5650029825682)⟩,⟨(6597995105121,6812450732353),(7672513967566,7830484510539)⟩,⟨(7668692628535,7826884425729),(8775120986731,8863765506634)⟩],⟨(9660825455785,9662685882775),(19027320478212,19096132034370)⟩⟩,⟨![⟨(3480040352624,3593152627600),(5104094960787,5209183938892)⟩,⟨(1221029777394,1301371277543),(2080364988025,2181734877656)⟩,⟨(5097644350391,5202799891279),(7177120038323,7249621871750)⟩],![⟨(6597995105121,6812450732353),(7672513967566,7830484510539)⟩,⟨(4367425389584,4654793899407),(5387512640069,5650029825682)⟩,⟨(7668692628535,7826884425729),(8775120986731,8863765506634)⟩],⟨(9660825455785,9662685882775),(19027320478212,19096132034370)⟩⟩,⟨![⟨(5858553528,7340677557),(161742398581,183274457869)⟩,⟨(5858553528,7340677557),(161742398581,183274457869)⟩,⟨(47811581411914,50207490905645),(66621029747427,70688569912711)⟩],![⟨(532973124536,667807135894),(1969632331357,2231840883352)⟩,⟨(532973124536,667807135894),(1969632331357,2231840883352)⟩,⟨(17981458529170,18882536174565),(20363585713096,21606882358485)⟩],⟨(140246393676538,142340236445640),(273569191545378,278696514386033)⟩⟩,⟨![⟨(3480040352624,3593152627600),(5104094960787,5209183938892)⟩,⟨(5097644350391,5202799891279),(7177120038323,7249621871750)⟩,⟨(1221029777394,1301371277543),(2080364988025,2181734877656)⟩],![⟨(6597995105121,6812450732353),(7672513967566,7830484510539)⟩,⟨(7668692628535,7826884425729),(8775120986731,8863765506634)⟩,⟨(4367425389584,4654793899407),(5387512640069,5650029825682)⟩],⟨(9660825455785,9662685882775),(19027320478212,19096132034370)⟩⟩,⟨![⟨(5858553528,7340677557),(161742398581,183274457869)⟩,⟨(39946215340597,41713031420140),(56681131380466,59838881039877)⟩,⟨(44571060213,52516259308),(395084339087,435726893558)⟩],![⟨(532973124536,667807135894),(1969632331357,2231840883352)⟩,⟨(16809444615323,17552924236143),(19166351181811,20234123427047)⟩,⟨(1185412083122,1396722627692),(2800147031894,3088199776596)⟩],⟨(103732480319235,105103152602863),(208306020308123,211885844775899)⟩⟩,⟨![⟨(33019588100608,34275457906799),(47870248171838,50271023969251)⟩,⟨(44571060213,52516259308),(395084339087,435726893558)⟩,⟨(44571060213,52516259308),(395084339087,435726893558)⟩],![⟨(15650901899500,16246169625899),(17989729352167,18891945414966)⟩,⟨(1185412083122,1396722627692),(2800147031894,3088199776596)⟩,⟨(1185412083122,1396722627692),(2800147031894,3088199776596)⟩],⟨(75405497758388,76265251937578),(157061314665112,159507525193731)⟩⟩,⟨![⟨(5430565470817,5531973006419),(13640285323449,13773258161052)⟩,⟨(7598768524122,7662263042703),(17492210921883,17800557426053)⟩,⟨(10298002520549,10307456836968),(22032912152242,22583585795554)⟩],![⟨(7862216907766,8009031828840),(11234630558386,11344151779486)⟩,⟨(8974702360687,9049694039139),(12332944142901,12550344917999)⟩,⟨(10110726732748,10120009116353),(13447822358546,13783926877170)⟩],⟨(41761149862746,42097472283653),(173000583184953,175790371665587)⟩⟩]
  eps := ![![(9611/100000:ℚ),(2243/25000:ℚ),(441/6250:ℚ)],![(9611/100000:ℚ),(441/6250:ℚ),(2243/25000:ℚ)],![(56861/100000:ℚ),(9859/100000:ℚ),(9859/100000:ℚ)],![(441/6250:ℚ),(9611/100000:ℚ),(2243/25000:ℚ)],![(5189/50000:ℚ),(5741/12500:ℚ),(2039/20000:ℚ)],![(10763/100000:ℚ),(10763/100000:ℚ),(19539/50000:ℚ)],![(7729/50000:ℚ),(14793/100000:ℚ),(14207/100000:ℚ)]]

private def path97_15 : TransverseBlockModel where
  bounds := ![![⟨(-249/400:ℚ),(-21/40:ℚ)⟩,⟨(18/25:ℚ),(2609/3200:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩],![⟨(18/25:ℚ),(2609/3200:ℚ)⟩,⟨(-249/400:ℚ),(-21/40:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩],![⟨(39/400:ℚ),(29/100:ℚ)⟩,⟨(39/400:ℚ),(29/100:ℚ)⟩,⟨(163/100:ℚ),(91/50:ℚ)⟩],![⟨(18/25:ℚ),(2609/3200:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(-249/400:ℚ),(-21/40:ℚ)⟩],![⟨(39/400:ℚ),(29/100:ℚ)⟩,⟨(307/200:ℚ),(69/40:ℚ)⟩,⟨(77/400:ℚ),(77/200:ℚ)⟩],![⟨(36/25:ℚ),(2609/1600:ℚ)⟩,⟨(77/400:ℚ),(77/200:ℚ)⟩,⟨(77/400:ℚ),(77/200:ℚ)⟩],![⟨(327/400:ℚ),(221/200:ℚ)⟩,⟨(73/80:ℚ),(6/5:ℚ)⟩,⟨(403/400:ℚ),(259/200:ℚ)⟩]]
  powers := ![⟨![⟨(1192684846010,1272066369130),(2092473053982,2194047059793)⟩,⟨(3382184058553,3495135269596),(5097644350391,5202799891279)⟩,⟨(5091199424115,5196421224650),(7325488563288,7394902553203)⟩],![⟨(4327201255368,4615206781419),(5399843367643,5661965606470)⟩,⟨(6524274804310,6742159084868),(7668692628535,7826884425729)⟩,⟨(7664871728880,7823284616883),(8846140035368,8929963232947)⟩],⟨(9439944930239,9442981527471),(19360117093640,19432022883542)⟩⟩,⟨![⟨(3382184058553,3495135269596),(5097644350391,5202799891279)⟩,⟨(1192684846010,1272066369130),(2092473053982,2194047059793)⟩,⟨(5091199424115,5196421224650),(7325488563288,7394902553203)⟩],![⟨(6524274804310,6742159084868),(7668692628535,7826884425729)⟩,⟨(4327201255368,4615206781419),(5399843367643,5661965606470)⟩,⟨(7664871728880,7823284616883),(8846140035368,8929963232947)⟩],⟨(9439944930239,9442981527471),(19360117093640,19432022883542)⟩⟩,⟨![⟨(4610151862,5818549996),(168233853593,190402915127)⟩,⟨(4610151862,5818549996),(168233853593,190402915127)⟩,⟨(47752964101000,50144013825810),(67956099185810,72149874557732)⟩],![⟨(484960090878,612076265026),(2000402539767,2264006125151)⟩,⟨(484960090878,612076265026),(2000402539767,2264006125151)⟩,⟨(17973188340170,18873128016038),(20515668151735,21781751768426)⟩],⟨(139944087769963,142031697287537),(283224263154354,288588709298302)⟩⟩,⟨![⟨(3382184058553,3495135269596),(5097644350391,5202799891279)⟩,⟨(5091199424115,5196421224650),(7325488563288,7394902553203)⟩,⟨(1192684846010,1272066369130),(2092473053982,2194047059793)⟩],![⟨(6524274804310,6742159084868),(7668692628535,7826884425729)⟩,⟨(7664871728880,7823284616883),(8846140035368,8929963232947)⟩,⟨(4327201255368,4615206781419),(5399843367643,5661965606470)⟩],⟨(9439944930239,9442981527471),(19360117093640,19432022883542)⟩⟩,⟨![⟨(4610151862,5818549996),(168233853593,190402915127)⟩,⟨(39404590210373,41129899979405),(57243360078169,60451074963390)⟩,⟨(43513239957,51307204001),(428568658246,471492006674)⟩],![⟨(484960090878,612076265026),(2000402539767,2264006125151)⟩,⟨(16723610949876,17455845676626),(19237424096842,20315421117712)⟩,⟨(1174248337542,1384576259060),(2891338561290,3180920942299)⟩],⟨(101363065122684,102689112903047),(212129024472725,215796571127889)⟩⟩,⟨![⟨(32118849077404,33311656068755),(47811581411914,50207490905645)⟩,⟨(43513239957,51307204001),(428568658246,471492006674)⟩,⟨(43513239957,51307204001),(428568658246,471492006674)⟩],![⟨(15489414099828,16064648952911),(17981458529170,18882536174565)⟩,⟨(1174248337542,1384576259060),(2891338561290,3180920942299)⟩,⟨(1174248337542,1384576259060),(2891338561290,3180920942299)⟩],⟨(71968176517980,72769684254967),(157102761418394,159549853714490)⟩⟩,⟨![⟨(5142918148292,5247601363827),(13764463537507,13902583669871)⟩,⟨(7392111028824,7460109360649),(17921732359736,18251481054632)⟩,⟨(10241985942223,10249641629134),(22869846987498,23468764973763)⟩],![⟨(7695451222090,7852090809903),(11272876097956,11385994283386)⟩,⟨(8877746403542,8959410754016),(12445647472038,12674639621273)⟩,⟨(10090067365452,10097609496158),(13637153284833,13994284506053)⟩],⟨(40112143196743,40426044848724),(180973327085566,183938182771565)⟩⟩]
  eps := ![![(2553/25000:ℚ),(949/10000:ℚ),(7527/100000:ℚ)],![(2553/25000:ℚ),(7527/100000:ℚ),(949/10000:ℚ)],![(30421/50000:ℚ),(10453/100000:ℚ),(10453/100000:ℚ)],![(7527/100000:ℚ),(2553/25000:ℚ),(949/10000:ℚ)],![(69/625:ℚ),(12099/25000:ℚ),(10833/100000:ℚ)],![(2869/25000:ℚ),(2869/25000:ℚ),(1633/4000:ℚ)],![(16449/100000:ℚ),(7847/50000:ℚ),(7517/50000:ℚ)]]

private def path97 : Fin 16 → TransverseBlockModel := ![path97_0,path97_1,path97_2,path97_3,path97_4,path97_5,path97_6,path97_7,path97_8,path97_9,path97_10,path97_11,path97_12,path97_13,path97_14,path97_15]

private def cell97 : TransverseTaylorCell 16 where
  path := path97
  rounded := ![![2010743714303,964376016305,688039191662,397989706189,700033334061,59606573136,357052564177],![964376016305,1971033179762,443615836506,-252549016293,410571167868,128732815062,-245594870997],![688039191662,443615836506,1357127979228,-119517067162,561678237013,642502592460,1324483275762],![397989706189,-252549016293,-119517067162,2441028689563,1175732472912,1852911120011,1875155976959],![700033334061,410571167868,561678237013,1175732472912,2476084804489,509673413884,2461399301358],![59606573136,128732815062,642502592460,1852911120011,509673413884,2511335336745,1971632957142],![357052564177,-245594870997,1324483275762,1875155976959,2461399301358,1971632957142,3920855879069]]

private theorem path97_0_valid : path97_0.Valid P K := by
  decide +kernel

private theorem path97_1_valid : path97_1.Valid P K := by
  decide +kernel

private theorem path97_2_valid : path97_2.Valid P K := by
  decide +kernel

private theorem path97_3_valid : path97_3.Valid P K := by
  decide +kernel

private theorem path97_4_valid : path97_4.Valid P K := by
  decide +kernel

private theorem path97_5_valid : path97_5.Valid P K := by
  decide +kernel

private theorem path97_6_valid : path97_6.Valid P K := by
  decide +kernel

private theorem path97_7_valid : path97_7.Valid P K := by
  decide +kernel

private theorem path97_8_valid : path97_8.Valid P K := by
  decide +kernel

private theorem path97_9_valid : path97_9.Valid P K := by
  decide +kernel

private theorem path97_10_valid : path97_10.Valid P K := by
  decide +kernel

private theorem path97_11_valid : path97_11.Valid P K := by
  decide +kernel

private theorem path97_12_valid : path97_12.Valid P K := by
  decide +kernel

private theorem path97_13_valid : path97_13.Valid P K := by
  decide +kernel

private theorem path97_14_valid : path97_14.Valid P K := by
  decide +kernel

private theorem path97_15_valid : path97_15.Valid P K := by
  decide +kernel


private def cell97StepRound : Fin 16 → Fin 7 → Fin 7 → ℤ := ![![![401256365795669,200486572058824,99310112324899,14027275273764,135612460981917,-35815064624082,86184639275204],![200486572058824,401112430363416,51217183930799,-121299671799916,14242653962856,-70999235164745,-84234526744778],![99310112324899,51217183930799,233557542612068,11644485024439,112109732518393,118831991075056,219304333077520],![14027275273764,-121299671799916,11644485024439,450432055185599,224409077636328,338045755126205,325109944747748],![135612460981917,14242653962856,112109732518393,224409077636328,450723822449791,124163223417144,436702818983028],![-35815064624082,-70999235164745,118831991075056,338045755126205,124163223417144,457104233984543,332055277538010],![86184639275204,-84234526744778,219304333077520,325109944747748,436702818983028,332055277538010,658391805133863]],![![341623444247716,170370059372029,89437594006104,20550796323774,115084581123205,-24479643221412,70742251536190],![170370059372029,341211934672428,47711550147142,-93840503257850,20889826279223,-47924614277302,-67037934019764],![89437594006104,47711550147142,205177412947133,5939712168846,96714144670120,103452005382274,194241208571126],![20550796323774,-93840503257850,5939712168846,388512143358348,192768463327414,291259146093061,284009391298049],![115084581123205,20889826279223,96714144670120,192768463327414,389285421427403,102425085687053,378808876770712],![-24479643221412,-47924614277302,103452005382274,291259146093061,102425085687053,395156977023825,291186241808648],![70742251536190,-67037934019764,194241208571126,284009391298049,378808876770712,291186241808648,577600055498651]],![![287784481414776,143042994888281,80152728059357,25725364948199,96804807332588,-14700565443689,57183832873381],![143042994888281,287031360742483,44388641992953,-69911290532221,26155079092809,-28147466860670,-51958097126071],![80152728059357,44388641992953,178343024365474,1067843531364,82243284712838,88966453045008,170164833926654],![25725364948199,-69911290532221,1067843531364,331893174221641,163872065496114,248832850617276,245739728411436],![96804807332588,26155079092809,82243284712838,163872065496114,333145769880832,83328479154507,325649594243971],![-14700565443689,-28147466860670,88966453045008,248832850617276,83328479154507,338454098202323,253107484351756],![57183832873381,-51958097126071,170164833926654,245739728411436,325649594243971,253107484351756,502261193520514]],![![239365157492750,118355540230277,71429076486037,29667837677166,80574883854069,-6359158378565,45334685369019],![118355540230277,238222873656971,41224724743676,-49225932583423,30171905689527,-11392737464640,-38821501703417],![71429076486037,41224724743676,153517977285695,-3137851302540,68926395746584,75599846434897,147695566343114],![29667837677166,-49225932583423,-3137851302540,280694548667259,137769756524317,210662665560579,210742895278831],![80574883854069,30171905689527,68926395746584,137769756524317,282400422143443,66523982411136,277473443679014],![-6359158378565,-11392737464640,75599846434897,210662665560579,66523982411136,287112457790513,218252832534941],![45334685369019,-38821501703417,147695566343114,210742895278831,277473443679014,218252832534941,433258071990003]],![![196123726805890,96187683200429,63240176414869,32463346558891,66297547755608,632949219182,35119926181804],![96187683200429,194480504195875,38192481427139,-31540725913947,33061021478769,2570466410677,-27470574141054],![63240176414869,38192481427139,130639805159184,-6740085037677,56738630360734,63322121990593,126841035008446],![32463346558891,-31540725913947,-6740085037677,234562201464488,114267175654107,176425186292950,178858001075434],![66297547755608,33061021478769,56738630360734,114267175654107,236733337127836,51775577218863,234030161963085],![632949219182,2570466410677,63322121990593,176425186292950,51775577218863,240774622866153,186452292250973],![35119926181804,-27470574141054,126841035008446,178858001075434,234030161963085,186452292250973,370345135327736]],![![157748134139745,76422796467769,55561207854587,34201923820111,53801640500999,6364989544587,26391486827808],![76422796467769,155532165190375,35262843446008,-16637454514755,34915872536404,13946749734545,-17775096364032],![55561207854587,35262843446008,109665910344217,-9739470329569,45668702287141,52116089051092,107573146214477],![34201923820111,-16637454514755,-9739470329569,193190049437981,93210409713056,145834490299699,149915277948291],![53801640500999,34915872536404,45668702287141,93210409713056,195800639924804,38936023914246,194985283282208],![6364989544587,13946749734545,52116089051092,145834490299699,38936023914246,199133250715366,157526047945437],![26391486827808,-17775096364032,107573146214477,149915277948291,194985283282208,157526047945437,313151239396054]],![![123979993671943,58972913244951,48367721236952,34947303801141,42938610829040,10899519138627,19023155682966],![58972913244951,121189267482227,32403247139228,-4376735093497,35776542261478,22860025516519,-9660476515444],![48367721236952,32403247139228,90561288818754,-12129735137786,35711916422059,41970424324305,89869317219170],![34947303801141,-4376735093497,-12129735137786,156355596102583,74502756703232,118683030906074,123801156346675],![42938610829040,35776542261478,35711916422059,74502756703232,159342115094435,27915177045711,160085210123166],![10899519138627,22860025516519,41970424324305,118683030906074,27915177045711,161964768467724,131349296030981],![19023155682966,-9660476515444,89869317219170,123801156346675,160085210123166,131349296030981,261387183035158]],![![94576084878085,43755046535234,41635576259460,34762183115499,33568090243239,14296443351649,12897082421341],![43755046535234,91245957485977,29577147609388,5403674704529,35706649410802,29454707089611,-3030012824186],![41635576259460,29577147609388,73297115658493,-13900982735093,26869602251735,32879155359968,73714635021710],![34762183115499,5403674704529,-13900982735093,123818479048436,58027750484719,94741867289344,100383894156134],![33568090243239,35706649410802,26869602251735,58027750484719,127089173960062,18600361241229,129068663737909],![14296443351649,29454707089611,32879155359968,94741867289344,18600361241229,129029113067564,107777949412663],![12897082421341,-3030012824186,73714635021710,100383894156134,129068663737909,107777949412663,214759637834143]],![![69330473929241,30705381467199,35342453838032,33698414741940,25566544651564,16601402458170,7911834701973],![30705381467199,65535923638199,26745398770286,12836434257334,34753587313614,33844524598378,2195385981571],![35342453838032,26745398770286,57852083161373,-15037830919570,19149841687886,24841965402375,59101021130396],![33698414741940,12836434257334,-15037830919570,95371570657019,43689664142355,73811396392444,79552692945644],![25566544651564,34753587313614,19149841687886,43689664142355,98811976518897,10898019685022,101711380983074],![16601402458170,33844524598378,24841965402375,73811396392444,10898019685022,100120773065507,86687338230141],![7911834701973,2195385981571,59101021130396,79552692945644,101711380983074,86687338230141,173014528717824]],![![48068115126995,19776194638253,29465802922294,31794996805036,18822952130175,17845789984452,3979015468028],![19776194638253,43926344213250,23863642680969,18025639108399,32947592073949,36111524963676,6076302312678],![29465802922294,23863642680969,44212595661334,-15516874532448,12568260885786,17865385848357,46026656106986],![31794996805036,18025639108399,-15516874532448,70843284851798,31414282888732,55722827890677,61216875375316],![18822952130175,32947592073949,12568260885786,31414282888732,74319970070437,4736124447637,77826031867969],![17845789984452,36111524963676,17865385848357,55722827890677,4736124447637,75071325556569,67971656438952],![3979015468028,6076302312678,46026656106986,61216875375316,77826031867969,67971656438952,135935766393264]],![![30647827750849,10938014957414,23984668612111,29081258416463,13240608413750,18047411015028,1024211186993],![10938014957414,26321506878927,20883577502551,21048586673300,30303730096573,36308789565262,8656607933710],![23984668612111,20883577502551,32372354014967,-15311707364019,7147822600944,11961969818387,34499951101503],![29081258416463,21048586673300,-15311707364019,50091162369023,21146601177210,40333024060134,45307977185781],![13240608413750,30303730096573,7147822600944,21146601177210,53457459024006,57127437529,57261758879054],![18047411015028,36308789565262,11961969818387,40333024060134,57127437529,53743501421956,51545488671563],![1024211186993,8656607933710,34499951101503,45307977185781,57261758879054,51545488671563,103348410309283]],![![16957839448979,4177688452206,18877897003527,25575411447185,8734049501635,17210355943493,-1014903234670],![4177688452206,12658233704461,17751301508245,21956794168012,26821377629054,34460219823617,9963959597348],![18877897003527,17751301508245,22333995918098,-14386876554080,2920182873869,7151955438687,24536500396046],![25575411447185,21956794168012,-14386876554080,33004805479118,12851611579256,27525967694811,31775998166739],![8734049501635,26821377629054,2920182873869,12851611579256,36105410095917,-3176630384587,39901446376720],![17210355943493,34460219823617,7151955438687,27525967694811,-3176630384587,36034226127014,37340278368394],![-1014903234670,9963959597348,24536500396046,31775998166739,39901446376720,37340278368394,75112372224687]],![![6916181756739,-500514836479,14125231029343,21285542876341,5228593147873,15324674193177,-2190255974486],![-500514836479,2908386585973,14406638469291,20776114243363,22484627855391,30559906665151,10008559155963],![14125231029343,14406638469291,14108963314448,-12700583673711,-73656249070,3463480014712,16162624138275],![21285542876341,20776114243363,-12700583673711,19503689890430,6514628040259,17211304968826,20592629672811],![5228593147873,22484627855391,-73656249070,6514628040259,22179258725292,-4985907747982,25662751534723],![15324674193177,30559906665151,3463480014712,17211304968826,-4985907747982,21873393318860,25307132049607],![-2190255974486,10008559155963,16162624138275,20592629672811,25662751534723,25307132049607,51125478670925]],![![470473747603,-3074708214209,9707040441281,16210850591164,2660215361966,12367052494333,-2542204502585],![-3074708214209,-2922116001628,10783393996338,17508354828728,17262991356439,24574389134988,8785567939055],![9707040441281,10783393996338,7718257846447,-10202948176858,-1782938117426,933004242281,9414437030412],![16210850591164,17508354828728,-10202948176858,9535985613949,2139873126160,9322639852145,11748579436156],![2660215361966,17262991356439,-1782938117426,2139873126160,11628540729967,-5374747598059,14496117331191],![12367052494333,24574389134988,933004242281,9322639852145,-5374747598059,11222456158338,15414035026470],![-2542204502585,8785567939055,9414437030412,11748579436156,14496117331191,15414035026470,31321044975122]],![![-2403394050115,-3505294675230,5604152423863,10340913288179,973983239888,8299760026097,-2101759064938],![-3505294675230,-4792912884818,6807416763557,12130835294502,11110734157135,16440334324910,6273196353847],![5604152423863,6807416763557,3193263206719,-6835127328494,-2145637963748,-393420161365,4339712598940],![10340913288179,12130835294502,-6835127328494,3079484277059,-247856946605,3818419740946,5255495614541],![973983239888,11110734157135,-2145637963748,-247856946605,4437274873476,-4329399110151,6385823140294],![8299760026097,16440334324910,-393420161365,3818419740946,-4329399110151,4076590176340,7647539691879],![-2101759064938,6273196353847,4339712598940,5255495614541,6385823140294,7647539691879,15668804954049]],![![-1701191853718,-1734351481986,1797752749618,3656286503855,123764993493,3070657434532,-890434571369],![-1734351481986,-2628680161736,2396646377998,4596864124105,3966976674263,6065231002196,2433769167949],![1797752749618,2396646377998,576388913361,-2529034794779,-1088047675141,-459834806241,998297877693],![3656286503855,4596864124105,-2529034794779,140458938513,-603786634227,680547226045,1145439299322],![123764993493,3966976674263,-1088047675141,-603786634227,624212442769,-1819082935209,1349938461619],![3070657434532,6065231002196,-459834806241,680547226045,-1819082935209,463548802756,2012066791781],![-890434571369,2433769167949,998297877693,1145439299322,1349938461619,2012066791781,4175151087937]]]

private theorem cell97StepRound0_valid :
    ∀ (a b : Fin 7), a≤b → (cell97StepRound (0 : Fin 16) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (0 : Fin 16) * (cell97.path (0 : Fin 16)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (0 : Fin 16) * (cell97.path (0 : Fin 16)).matrix K a b) ≤ (cell97StepRound (0 : Fin 16) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell97StepRound1_valid :
    ∀ (a b : Fin 7), a≤b → (cell97StepRound (1 : Fin 16) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (1 : Fin 16) * (cell97.path (1 : Fin 16)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (1 : Fin 16) * (cell97.path (1 : Fin 16)).matrix K a b) ≤ (cell97StepRound (1 : Fin 16) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell97StepRound2_valid :
    ∀ (a b : Fin 7), a≤b → (cell97StepRound (2 : Fin 16) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (2 : Fin 16) * (cell97.path (2 : Fin 16)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (2 : Fin 16) * (cell97.path (2 : Fin 16)).matrix K a b) ≤ (cell97StepRound (2 : Fin 16) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell97StepRound3_valid :
    ∀ (a b : Fin 7), a≤b → (cell97StepRound (3 : Fin 16) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (3 : Fin 16) * (cell97.path (3 : Fin 16)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (3 : Fin 16) * (cell97.path (3 : Fin 16)).matrix K a b) ≤ (cell97StepRound (3 : Fin 16) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell97StepRound4_valid :
    ∀ (a b : Fin 7), a≤b → (cell97StepRound (4 : Fin 16) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (4 : Fin 16) * (cell97.path (4 : Fin 16)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (4 : Fin 16) * (cell97.path (4 : Fin 16)).matrix K a b) ≤ (cell97StepRound (4 : Fin 16) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell97StepRound5_valid :
    ∀ (a b : Fin 7), a≤b → (cell97StepRound (5 : Fin 16) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (5 : Fin 16) * (cell97.path (5 : Fin 16)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (5 : Fin 16) * (cell97.path (5 : Fin 16)).matrix K a b) ≤ (cell97StepRound (5 : Fin 16) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell97StepRound6_valid :
    ∀ (a b : Fin 7), a≤b → (cell97StepRound (6 : Fin 16) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (6 : Fin 16) * (cell97.path (6 : Fin 16)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (6 : Fin 16) * (cell97.path (6 : Fin 16)).matrix K a b) ≤ (cell97StepRound (6 : Fin 16) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell97StepRound7_valid :
    ∀ (a b : Fin 7), a≤b → (cell97StepRound (7 : Fin 16) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (7 : Fin 16) * (cell97.path (7 : Fin 16)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (7 : Fin 16) * (cell97.path (7 : Fin 16)).matrix K a b) ≤ (cell97StepRound (7 : Fin 16) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell97StepRound8_valid :
    ∀ (a b : Fin 7), a≤b → (cell97StepRound (8 : Fin 16) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (8 : Fin 16) * (cell97.path (8 : Fin 16)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (8 : Fin 16) * (cell97.path (8 : Fin 16)).matrix K a b) ≤ (cell97StepRound (8 : Fin 16) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell97StepRound9_valid :
    ∀ (a b : Fin 7), a≤b → (cell97StepRound (9 : Fin 16) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (9 : Fin 16) * (cell97.path (9 : Fin 16)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (9 : Fin 16) * (cell97.path (9 : Fin 16)).matrix K a b) ≤ (cell97StepRound (9 : Fin 16) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell97StepRound10_valid :
    ∀ (a b : Fin 7), a≤b → (cell97StepRound (10 : Fin 16) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (10 : Fin 16) * (cell97.path (10 : Fin 16)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (10 : Fin 16) * (cell97.path (10 : Fin 16)).matrix K a b) ≤ (cell97StepRound (10 : Fin 16) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell97StepRound11_valid :
    ∀ (a b : Fin 7), a≤b → (cell97StepRound (11 : Fin 16) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (11 : Fin 16) * (cell97.path (11 : Fin 16)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (11 : Fin 16) * (cell97.path (11 : Fin 16)).matrix K a b) ≤ (cell97StepRound (11 : Fin 16) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell97StepRound12_valid :
    ∀ (a b : Fin 7), a≤b → (cell97StepRound (12 : Fin 16) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (12 : Fin 16) * (cell97.path (12 : Fin 16)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (12 : Fin 16) * (cell97.path (12 : Fin 16)).matrix K a b) ≤ (cell97StepRound (12 : Fin 16) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell97StepRound13_valid :
    ∀ (a b : Fin 7), a≤b → (cell97StepRound (13 : Fin 16) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (13 : Fin 16) * (cell97.path (13 : Fin 16)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (13 : Fin 16) * (cell97.path (13 : Fin 16)).matrix K a b) ≤ (cell97StepRound (13 : Fin 16) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell97StepRound14_valid :
    ∀ (a b : Fin 7), a≤b → (cell97StepRound (14 : Fin 16) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (14 : Fin 16) * (cell97.path (14 : Fin 16)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (14 : Fin 16) * (cell97.path (14 : Fin 16)).matrix K a b) ≤ (cell97StepRound (14 : Fin 16) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell97StepRound15_valid :
    ∀ (a b : Fin 7), a≤b → (cell97StepRound (15 : Fin 16) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (15 : Fin 16) * (cell97.path (15 : Fin 16)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (15 : Fin 16) * (cell97.path (15 : Fin 16)).matrix K a b) ≤ (cell97StepRound (15 : Fin 16) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell97Step_valid (i : Fin 16) :
    ∀ (a b : Fin 7), a≤b → (cell97StepRound i a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator i * (cell97.path i).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator i * (cell97.path i).matrix K a b) ≤ (cell97StepRound i a b : ℚ) + 1 := by
  fin_cases i
  · exact cell97StepRound0_valid
  · exact cell97StepRound1_valid
  · exact cell97StepRound2_valid
  · exact cell97StepRound3_valid
  · exact cell97StepRound4_valid
  · exact cell97StepRound5_valid
  · exact cell97StepRound6_valid
  · exact cell97StepRound7_valid
  · exact cell97StepRound8_valid
  · exact cell97StepRound9_valid
  · exact cell97StepRound10_valid
  · exact cell97StepRound11_valid
  · exact cell97StepRound12_valid
  · exact cell97StepRound13_valid
  · exact cell97StepRound14_valid
  · exact cell97StepRound15_valid

private theorem cell97Step_bounds : ∀ (a b : Fin 7), a≤b →
    1000 * ((cell97.rounded a b : ℚ) - 1) ≤ (∑ i : Fin 16, (cell97StepRound i a b : ℚ)) ∧
    (∑ i : Fin 16, (cell97StepRound i a b : ℚ)) + 16 ≤ 1000 * ((cell97.rounded a b : ℚ) + 1) := by
  decide +kernel

private theorem cell97_round0 : ∀ (b : Fin 7), 0≤b →
    |transverseScale*cell97.matrix K 0 b-(cell97.rounded 0 b:ℚ)|≤1 := by
  intro b hb
  have hRound := cell97Step_bounds 0 b hb
  exact transverse_round_of_weighted_steps cell97 K 0 b (fun i => cell97StepRound i 0 b)
    (fun i => cell97Step_valid i 0 b hb) hRound.1 hRound.2

private theorem cell97_round1 : ∀ (b : Fin 7), 1≤b →
    |transverseScale*cell97.matrix K 1 b-(cell97.rounded 1 b:ℚ)|≤1 := by
  intro b hb
  have hRound := cell97Step_bounds 1 b hb
  exact transverse_round_of_weighted_steps cell97 K 1 b (fun i => cell97StepRound i 1 b)
    (fun i => cell97Step_valid i 1 b hb) hRound.1 hRound.2

private theorem cell97_round2 : ∀ (b : Fin 7), 2≤b →
    |transverseScale*cell97.matrix K 2 b-(cell97.rounded 2 b:ℚ)|≤1 := by
  intro b hb
  have hRound := cell97Step_bounds 2 b hb
  exact transverse_round_of_weighted_steps cell97 K 2 b (fun i => cell97StepRound i 2 b)
    (fun i => cell97Step_valid i 2 b hb) hRound.1 hRound.2

private theorem cell97_round3 : ∀ (b : Fin 7), 3≤b →
    |transverseScale*cell97.matrix K 3 b-(cell97.rounded 3 b:ℚ)|≤1 := by
  intro b hb
  have hRound := cell97Step_bounds 3 b hb
  exact transverse_round_of_weighted_steps cell97 K 3 b (fun i => cell97StepRound i 3 b)
    (fun i => cell97Step_valid i 3 b hb) hRound.1 hRound.2

private theorem cell97_round4 : ∀ (b : Fin 7), 4≤b →
    |transverseScale*cell97.matrix K 4 b-(cell97.rounded 4 b:ℚ)|≤1 := by
  intro b hb
  have hRound := cell97Step_bounds 4 b hb
  exact transverse_round_of_weighted_steps cell97 K 4 b (fun i => cell97StepRound i 4 b)
    (fun i => cell97Step_valid i 4 b hb) hRound.1 hRound.2

private theorem cell97_round5 : ∀ (b : Fin 7), 5≤b →
    |transverseScale*cell97.matrix K 5 b-(cell97.rounded 5 b:ℚ)|≤1 := by
  intro b hb
  have hRound := cell97Step_bounds 5 b hb
  exact transverse_round_of_weighted_steps cell97 K 5 b (fun i => cell97StepRound i 5 b)
    (fun i => cell97Step_valid i 5 b hb) hRound.1 hRound.2

private theorem cell97_round6 : ∀ (b : Fin 7), 6≤b →
    |transverseScale*cell97.matrix K 6 b-(cell97.rounded 6 b:ℚ)|≤1 := by
  intro b hb
  have hRound := cell97Step_bounds 6 b hb
  exact transverse_round_of_weighted_steps cell97 K 6 b (fun i => cell97StepRound i 6 b)
    (fun i => cell97Step_valid i 6 b hb) hRound.1 hRound.2

private theorem cell97_valid : (cell97).ShiftValid P K 0 := by
  refine TransverseTaylorCell.shiftValid_of_upper_rounding ?_ ?_ ?_ ?_ ?_
  · intro j
    fin_cases j
    · exact path97_0_valid
    · exact path97_1_valid
    · exact path97_2_valid
    · exact path97_3_valid
    · exact path97_4_valid
    · exact path97_5_valid
    · exact path97_6_valid
    · exact path97_7_valid
    · exact path97_8_valid
    · exact path97_9_valid
    · exact path97_10_valid
    · exact path97_11_valid
    · exact path97_12_valid
    · exact path97_13_valid
    · exact path97_14_valid
    · exact path97_15_valid
  · decide +kernel
  · decide +kernel
  · intro a
    fin_cases a
    · exact cell97_round0
    · exact cell97_round1
    · exact cell97_round2
    · exact cell97_round3
    · exact cell97_round4
    · exact cell97_round5
    · exact cell97_round6
  · decide +kernel

private def spatial97 : Fin 3 → Fin 3 → RatInterval := ![![⟨(-249/400:ℚ),(-21/40:ℚ)⟩,⟨(18/25:ℚ),(163/200:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩],![⟨(18/25:ℚ),(163/200:ℚ)⟩,⟨(-249/400:ℚ),(-21/40:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩],![⟨(18/25:ℚ),(163/200:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(-249/400:ℚ),(-21/40:ℚ)⟩]]

private theorem spatial97_matches : ∀ a b, spatial97 a b =
    transverseDiagMeanContractBox (transverseMeanContractBox (seedBox 97) M) D a b := by
  decide +kernel

private theorem cell97_path_matches : ∀ (j : Fin 16) (r : Fin 7) (l : Fin 3),
    ((cell97).path j).bounds r l =
      transverseCoupledDiagonalPathBlocks spatial97 D M (transverseMeshInterval j) r l := by
  decide +kernel

theorem seed97_slack : SeedSlack 97 := by
  intro p k hp hk Y hY hM hD hBox
  have hp₂ : 2<p := (by norm_num [P] : (2:ℝ)<P.lo).trans_le hp.1
  have hLeaf (a b : Fin 3) : (spatial97 a b).Contains (Y a b) := by
    rw [spatial97_matches]
    exact transverseDiagMeanContractBox_contains (transverseMeanContractBox_contains hY hM) hD a b
  apply TransverseTaylorCell.sound_shifted (c:=cell97) (P:=P) (K:=K)
    (by norm_num) cell97_valid hp hk hp₂ (by norm_num) (by norm_num) (by norm_num) hBox
  · exact (seamTransverseSquares_le_box hBox).trans (by norm_num : _≤((13227/160000:ℚ):ℝ))
  · norm_num [P,budget,transverseScale]
  · intro t ht r
    exact block_rows_not_zero (by norm_num) (by norm_num) (by norm_num) (orbit_line_mem_box hBox ht) r
  · intro j t ht r l
    rw [cell97_path_matches]
    have ht' : (transverseMeshInterval j).Contains t := by
      simpa [transverseMeshInterval,RatInterval.Contains,Rat.cast_div] using ht
    have left : (0:ℝ)≤(j.val:ℝ)/((16:ℕ):ℝ) := by positivity
    have right : ((j.val+1:ℕ):ℝ)/((16:ℕ):ℝ)≤1 := (div_le_one (by norm_num)).2
      (by exact_mod_cast Nat.succ_le_of_lt j.isLt)
    exact transverseCoupledDiagonalPathBlocks_contains hLeaf hM hD ht'
      (left.trans ht.1) (ht.2.trans right) r l

end HlawkaSchatten.MiddlePrimal.Hlawka320StrongSlice2
end
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold HlawkaSchatten.MiddlePrimal
open HlawkaSchatten.MiddlePrimal.Hlawka320StrongSlice2

private theorem seamPublicOrbit (Y : Triple) : orbitAverage Y=(fun i j => if j=i then (Y 0 0+Y 1 1+Y 2 2)/3 else (Y 0 1+Y 0 2+Y 1 0+Y 1 2+Y 2 0+Y 2 1)/6) := by
  funext i j
  exact orbitAverage_apply Y i j

private theorem seamPublicSeed_iff (code : Fin 512) (Y : Triple) :
    (∀ (i j : Fin 3),
      let lo : ℚ := if i=j then -(18/25:ℚ) else (18/25:ℚ)
      let hi : ℚ := if i=j then -(21/40:ℚ) else (91/100:ℚ)
      let mid := (lo+hi)/2
      if (code.val:ℕ).testBit (8-(i.val*3+j.val))
        then (mid:ℝ)≤Y i j ∧ Y i j≤(hi:ℝ)
        else (lo:ℝ)≤Y i j ∧ Y i j≤(mid:ℝ)) ↔
    (∀ i j,(seamTransverseGridCell ((21/40:ℚ)) ((18/25:ℚ)) ((18/25:ℚ)) ((91/100:ℚ)) code i j).Contains (Y i j)) := by
  constructor <;> intro H i j
  all_goals
    have h := H i j
    by_cases he : i=j
    · subst j
      cases hb : code.val.testBit (8-(i.val*3+i.val)) <;>
        simpa [seamTransverseGridCell,seamTransverseEntry,decodedMiddleCell,halfInterval,
          RatInterval.Contains,HlawkaSchatten.MiddlePrimal.midpoint,hb] using h
    · cases hb : code.val.testBit (8-(i.val*3+j.val)) <;>
      simpa [seamTransverseGridCell,seamTransverseEntry,decodedMiddleCell,halfInterval,
        RatInterval.Contains,HlawkaSchatten.MiddlePrimal.midpoint,he,hb] using h

theorem solution (r : Fin 1) (p k : ℝ) (Y : Fin 3 → Fin 3 → ℝ) :
    ((16/5:ℚ):ℝ)≤p → p≤((33/10:ℚ):ℝ) → ((11629/10000:ℚ):ℝ)≤k → k≤((11993/10000:ℚ):ℝ) →
    (∀ i j, if i=j then -((18/25:ℚ):ℝ)≤Y i j ∧ Y i j≤-((21/40:ℚ):ℝ)
      else ((18/25:ℚ):ℝ)≤Y i j ∧ Y i j≤((91/100:ℚ):ℝ)) → (Y 0 1+Y 0 2+Y 1 0+Y 1 2+Y 2 0+Y 2 1)/6=((41/50:ℚ):ℝ) →
    (((-121/200:ℚ):ℝ)≤(Y 0 0+Y 1 1+Y 2 2)/3 ∧ (Y 0 0+Y 1 1+Y 2 2)/3≤((-117/200:ℚ):ℝ)) →
    (∀ (i j : Fin 3),
      let lo : ℚ := if i=j then -(18/25:ℚ) else (18/25:ℚ)
      let hi : ℚ := if i=j then -(21/40:ℚ) else (91/100:ℚ)
      let mid := (lo+hi)/2
      if ((347 >>> (9*r.val)) % 512:ℕ).testBit (8-(i.val*3+j.val))
        then (mid:ℝ)≤Y i j ∧ Y i j≤(hi:ℝ)
        else (lo:ℝ)≤Y i j ∧ Y i j≤(mid:ℝ)) →
    tripleDeficit p k (fun i j => if j=i then (Y 0 0+Y 1 1+Y 2 2)/3 else (Y 0 1+Y 0 2+Y 1 0+Y 1 2+Y 2 0+Y 2 1)/6)-((0:ℚ):ℝ)≤tripleDeficit p k Y := by
  intro hp0 hp1 hk0 hk1 hb hm hd hSeed
  have hp : P.Contains p := ⟨hp0,hp1⟩
  have hk : K.Contains k := ⟨hk0,hk1⟩
  have hmean : M.Contains (averageOffDiagonal Y) := ⟨le_of_eq hm.symm,le_of_eq hm⟩
  rw [←seamPublicOrbit Y]
  fin_cases r
  · have hs : ∀ a b,(seedBox 97 a b).Contains (Y a b) :=
      (seamPublicSeed_iff (middleHessianRepresentative 97) Y).mp hSeed
    exact seed97_slack hp hk hs hmean hd hb

#print axioms solution
