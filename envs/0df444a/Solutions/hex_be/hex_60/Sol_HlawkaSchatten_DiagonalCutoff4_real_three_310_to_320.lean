-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.real_three_310_to_320
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-03T22:08:48.035939+00:00
-- url     : https://prove2.me/submissions/c8d2051e-4753-4b28-965e-5237235a7bf3

import Definitions.hex_2f.hex_03.Def_Hlawka310ClippedReplayCore
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_0b.hex_49.Def_HlawkaSchatten_DiagonalConstruction_ScalarBounds
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Function
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_40.hex_83.Def_HlawkaSchatten_DiagonalConstruction_Localization
import Definitions.hex_da.hex_a2.Def_HlawkaSchatten_DiagonalConstruction_NormHessian
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Definitions.hex_ee.hex_94.Def_HlawkaSchatten_DiagonalConstruction_BoxGeometry
import Definitions.hex_da.hex_95.Def_HlawkaSchatten_DiagonalConstruction_BoxCoordinates
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.GCongr
import Definitions.hex_14.hex_9c.Def_HlawkaSchatten_DiagonalConstruction_BoxConvexity
import Definitions.hex_67.hex_a4.Def_HlawkaSchatten_DiagonalConstruction_BoxHessian
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Module
import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Deriv
import Definitions.hex_f6.hex_24.Def_Hlawka310RealMissionGeometry
import Theorems.hex_7d.hex_e1.Thm_Hlawka310_adverse_310_all
import Theorems.hex_99.hex_a9.Thm_Hlawka310_moving_310_tube
import Theorems.hex_99.hex_e9.Thm_Hlawka310_small_row_310_exact_physical
import Theorems.hex_f0.hex_a7.Thm_Hlawka310_positive_310_tails
import Theorems.hex_48.hex_21.Thm_Hlawka310_positive_310_box
import Theorems.hex_f1.hex_94.Thm_Hlawka310_frame_310_bounds
import Theorems.hex_74.hex_84.Thm_Hlawka310_normalize_310_patterns

set_option Elab.async false
open scoped BigOperators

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


/-- The `p`-norm scales homogeneously. -/
theorem lpNorm_smul [NormedSpace ℝ E] {p : ℝ} (hp : 0 < p)
    (c : ℝ) (x : ι → E) : lpNorm p (c • x) = |c| * lpNorm p x := by
  unfold lpNorm
  simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs,
    Real.mul_rpow (abs_nonneg c) (norm_nonneg _), ← Finset.mul_sum]
  rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) _)
    (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg (x i)) _),
    ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one]








/-- The `p`-norm is invariant under coordinate permutation. -/
theorem lpNorm_comp_equiv {κ : Type*} [Fintype κ]
    (p : ℝ) (x : κ → E) (e : ι ≃ κ) : lpNorm p (x ∘ e) = lpNorm p x := by
  unfold lpNorm
  congr 1
  exact e.sum_comp (fun i ↦ ‖x i‖ ^ p)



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
end HlawkaSchatten.DiagonalRealBundle
namespace HlawkaSchatten.DiagonalRealBundle
end HlawkaSchatten.DiagonalRealBundle

set_option autoImplicit false
namespace HlawkaSchatten.DiagonalCutoff12
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators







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




theorem abs_signValue (b : Bool) : |signValue b|=1 := by
  cases b <;> norm_num [signValue]



end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
namespace HlawkaSchatten.DiagonalCutoff4





end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalCutoff4
namespace HlawkaSchatten.DiagonalConstruction
variable {ι : Type*} [Fintype ι]
theorem hlawkaDeficit_eq (p K : ℝ) (x y z : ι → ℝ) :
    hlawkaDeficit p K x y z =
      K * pairGapSum (lpNorm p) x y z - tripleGap (lpNorm p) x y z := by
  unfold hlawkaDeficit pairGapSum pairGap tripleGap
  ring
end HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.DiagonalFailureBundle.Failure
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
section Deficit
variable {ι : Type*} [Fintype ι]

theorem hlawkaDeficit_eq (p K : ℝ) (x y z : ι → ℝ) :
    hlawkaDeficit p K x y z =
      K * pairGapSum (lpNorm p) x y z - tripleGap (lpNorm p) x y z := by
  unfold hlawkaDeficit pairGapSum pairGap tripleGap
  ring

theorem hlawkaDeficit_swap_left (p K : ℝ) (x y z : ι → ℝ) :
    hlawkaDeficit p K y x z = hlawkaDeficit p K x y z := by
  simp only [hlawkaDeficit, add_comm, add_left_comm, add_assoc]

theorem hlawkaDeficit_swap_right (p K : ℝ) (x y z : ι → ℝ) :
    hlawkaDeficit p K x z y = hlawkaDeficit p K x y z := by
  simp only [hlawkaDeficit, add_comm, add_left_comm, add_assoc]

theorem hlawkaDeficit_smul {p : ℝ} (hp : 0 < p) (K c : ℝ) (x y z : ι → ℝ) :
    hlawkaDeficit p K (c • x) (c • y) (c • z) = |c| * hlawkaDeficit p K x y z := by
  simp only [hlawkaDeficit, ← smul_add, lpNorm_smul hp]
  ring



theorem failure_ne_zero {p K : ℝ} (hp : 1 ≤ p) (hK : 1 ≤ K)
    (x y z : ι → ℝ) (hf : hlawkaDeficit p K x y z < 0) :
    x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 := by
  have hfirst (u v w : ι → ℝ) (h : hlawkaDeficit p K u v w < 0) : u ≠ 0 := by
    intro hu
    subst u
    simp only [hlawkaDeficit, lpNorm_zero (zero_lt_one.trans_le hp), zero_add] at h
    have ht := lpNorm_add hp v w
    have hm := mul_nonneg (sub_nonneg.mpr hK)
      (show 0 ≤ lpNorm p v + lpNorm p w - lpNorm p (v + w) by linarith)
    nlinarith
  refine ⟨hfirst x y z hf, hfirst y x z ?_, hfirst z x y ?_⟩
  · rwa [hlawkaDeficit_swap_left]
  · rwa [hlawkaDeficit_swap_left, hlawkaDeficit_swap_right]

theorem normalized_failure_total_lt_one {p K : ℝ} (hp : 1 ≤ p) (hK : 0 ≤ K)
    (x y z : ι → ℝ) (hS : lpNorm p x + lpNorm p y + lpNorm p z = 1)
    (hf : hlawkaDeficit p K x y z < 0) : lpNorm p (x + y + z) < 1 := by
  rw [hlawkaDeficit_eq, tripleGap, hS] at hf
  have hprod := mul_nonneg hK (pairGapSum_nonneg hp x y z)
  linarith



end Deficit



end HlawkaSchatten.DiagonalFailureBundle.Failure
namespace HlawkaSchatten.DiagonalFailureBundle
end HlawkaSchatten.DiagonalFailureBundle
namespace HlawkaSchatten.DiagonalCutoff8
theorem norm_le_three_root_max {p : ℝ} (hp : 0 < p) (x : Fin 3 → ℝ)
    (i : Fin 3) (hi : ∀ j, |x j| ≤ |x i|) :
    lpNorm p x ≤ (3 : ℝ) ^ (1 / p) * |x i| := by
  have hsum : (∑ j, |x j| ^ p) ≤ 3 * |x i| ^ p := by
    calc
      _ ≤ ∑ _ : Fin 3, |x i| ^ p :=
        Finset.sum_le_sum fun j _ ↦ Real.rpow_le_rpow (abs_nonneg _) (hi j) hp.le
      _ = _ := by simp
  have h := Real.rpow_le_rpow
    (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg (x j)) p)
    hsum (one_div_nonneg.mpr hp.le)
  rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul (abs_nonneg (x i)), mul_one_div_cancel hp.ne', Real.rpow_one] at h
  simpa only [lpNorm, Real.norm_eq_abs] using h
end HlawkaSchatten.DiagonalCutoff8
namespace HlawkaSchatten.DiagonalRealBundle
theorem exists_ordered_indices (a : Fin 3 → ℝ) :
    ∃ j k l : Fin 3, j ≠ k ∧ j ≠ l ∧ k ≠ l ∧ a k ≤ a l ∧ a l ≤ a j := by
  by_cases h01 : a 0 ≤ a 1
  · by_cases h12 : a 1 ≤ a 2
    · exact ⟨2, 0, 1, by decide, by decide, by decide, h01, h12⟩
    · by_cases h02 : a 0 ≤ a 2
      · exact ⟨1, 0, 2, by decide, by decide, by decide, h02, le_of_not_ge h12⟩
      · exact ⟨1, 2, 0, by decide, by decide, by decide, le_of_not_ge h02, h01⟩
  · by_cases h02 : a 0 ≤ a 2
    · exact ⟨2, 1, 0, by decide, by decide, by decide, le_of_not_ge h01, h02⟩
    · by_cases h12 : a 1 ≤ a 2
      · exact ⟨0, 1, 2, by decide, by decide, by decide, h12, le_of_not_ge h02⟩
      · exact ⟨0, 2, 1, by decide, by decide, by decide, le_of_not_ge h12, le_of_not_ge h01⟩
end HlawkaSchatten.DiagonalRealBundle

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalRealBundle
open HlawkaSchatten.DiagonalFailureBundle
namespace HlawkaSchatten.DiagonalCutoff4


theorem signedPair_choose (X : Fin 3 → Fin 3 → ℝ) (i h : Fin 3) :
    signedPair X (fun i h => decide (0 ≤ pair X i h)) i h = |pair X i h| := by
  by_cases hh : 0 ≤ pair X i h
  · simp [signedPair,signValue,hh,abs_of_nonneg hh]
  · simp [signedPair,signValue,hh,abs_of_neg (lt_of_not_ge hh)]

theorem exists_ordered_chart {p k A d : ℝ} (hp : 0 < p) (hd : 0 ≤ d)
    (hdroot : d*(3 : ℝ)^(1/p) ≤ 1)
    (X : Fin 3 → Fin 3 → ℝ) (hX : RawFrame p k A X) :
    ∃ orders signs, OrderedChart p k A d X orders signs := by
  classical
  have hsort (i : Fin 3) : ∃ o : Fin 3 → Fin 3, Function.Bijective o ∧
      |pair X i (o 2)| ≤ |pair X i (o 1)| ∧ |pair X i (o 1)| ≤ |pair X i (o 0)| := by
    obtain ⟨j,k,l,hjk,hjl,hkl,hlo,hhi⟩ := exists_ordered_indices (fun h => |pair X i h|)
    let o : Fin 3 → Fin 3 := ![j,l,k]
    have hinj : Function.Injective o := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [o,Ne.symm hjk,Ne.symm hjl,Ne.symm hkl]
    exact ⟨o,hinj.bijective_of_finite,hlo,hhi⟩
  choose orders hperm hsmall hbig using hsort
  let signs : Fin 3 → Fin 3 → Bool := fun i h => decide (0 ≤ pair X i h)
  refine ⟨orders,signs,hX,hperm,?_,?_⟩
  · intro i
    have hmax (h : Fin 3) : |pair X i h| ≤ |pair X i (orders i 0)| := by
      obtain ⟨j,rfl⟩ := (hperm i).2 h
      fin_cases j
      · exact le_rfl
      · exact hbig i
      · exact (hsmall i).trans (hbig i)
    have hn := HlawkaSchatten.DiagonalCutoff8.norm_le_three_root_max hp (pair X i) (orders i 0) hmax
    have h1 := mul_le_mul_of_nonneg_left hn hd
    have h2 := mul_le_mul_of_nonneg_right hdroot (abs_nonneg (pair X i (orders i 0)))
    change d*lpNorm p (pair X i) ≤ signedPair X (fun i h => decide (0 ≤ pair X i h)) i (orders i 0)
    rw [signedPair_choose]
    nlinarith only [h1,h2]
  · intro i
    simp only [signs,signedPair_choose]
    exact ⟨abs_nonneg _,hsmall i,hbig i⟩


theorem total_transform (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (X : Fin 3 → Fin 3 → ℝ) :
    total (transform r c s X) = fun h => signValue (s h)*total X (c h) := by
  ext h
  simp only [total,Finset.sum_apply,transform,← Finset.mul_sum]
  rw [Equiv.sum_comp r (fun j => X j (c h))]

theorem pair_transform (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (X : Fin 3 → Fin 3 → ℝ) (i : Fin 3) :
    pair (transform r c s X) i = fun h => signValue (s h)*pair X (r i) (c h) := by
  ext h
  simp only [pair,Pi.sub_apply,total_transform,transform]
  ring

theorem norm_transform (p : ℝ) (c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (x : Fin 3 → ℝ) :
    lpNorm p (fun h => signValue (s h)*x (c h)) = lpNorm p x := by
  calc
    _ = lpNorm p (x ∘ c) := by simp [lpNorm, Real.norm_eq_abs, abs_mul, abs_signValue]
    _ = _ := lpNorm_comp_equiv p x c

theorem rawFrame_transform {p k A : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    (hX : RawFrame p k A X) (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) :
    RawFrame p k A (transform r c s X) := by
  have hr (j : Fin 3) : lpNorm p (transform r c s X j)=lpNorm p (X (r j)) := norm_transform p c s _
  have ht : lpNorm p (total (transform r c s X))=lpNorm p (total X) := by
    rw [total_transform,norm_transform]
  have hp (i : Fin 3) : lpNorm p (pair (transform r c s X) i)=lpNorm p (pair X (r i)) := by
    rw [pair_transform,norm_transform]
  constructor
  · simp_rw [hr]
    rw [Equiv.sum_comp r (fun j => lpNorm p (X j))]
    exact hX.sum
  · intro j; rw [hr,ht]; exact hX.row_total (r j)
  · rw [ht]; exact hX.total_one
  · rw [ht]; exact hX.total_cap
  · simp_rw [ht,hp]
    rw [Equiv.sum_comp r (fun j => lpNorm p (pair X j))]
    exact hX.linear_failure

theorem signValue_beq_mul (a b : Bool) : signValue (a==b)*signValue b=signValue a := by
  cases a <;> cases b <;> norm_num [signValue]

theorem signedPair_transform (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (X : Fin 3 → Fin 3 → ℝ) (signs : Fin 3 → Fin 3 → Bool) (i h : Fin 3) :
    signedPair (transform r c s X) (fun i h => signs (r i) (c h)==s h) i h =
      signedPair X signs (r i) (c h) := by
  simp only [signedPair,pair_transform]
  rw [← mul_assoc,signValue_beq_mul]

theorem orderedChart_transform {p k A d : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    {orders : Fin 3 → Fin 3 → Fin 3} {signs : Fin 3 → Fin 3 → Bool}
    (hX : OrderedChart p k A d X orders signs)
    (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) :
    OrderedChart p k A d (transform r c s X)
      (fun i h => c.symm (orders (r i) h)) (fun i h => signs (r i) (c h)==s h) := by
  constructor
  · exact rawFrame_transform hX.raw r c s
  · intro i; exact c.symm.bijective.comp (hX.permutation (r i))
  · intro i
    rw [signedPair_transform,c.apply_symm_apply,pair_transform,norm_transform]
    exact hX.main (r i)
  · intro i
    simp only [signedPair_transform,c.apply_symm_apply]
    exact hX.ordered (r i)








end HlawkaSchatten.DiagonalCutoff4
namespace HlawkaSchatten.DiagonalCutoff4
end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4






end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
open HlawkaSchatten.DiagonalFailureBundle HlawkaSchatten.DiagonalRealBundle
namespace HlawkaSchatten.DiagonalCutoff4


end HlawkaSchatten.DiagonalCutoff4


namespace HlawkaSchatten.DiagonalCutoff12
end HlawkaSchatten.DiagonalCutoff12
namespace HlawkaSchatten.DiagonalCutoff6
end HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.DiagonalConstruction













end HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.DiagonalCutoff4








end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option exponentiation.threshold 40000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle
namespace HlawkaSchatten.DiagonalCutoff4
end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators
namespace HlawkaSchatten.DiagonalCutoff6


end HlawkaSchatten.DiagonalCutoff6
set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4


end HlawkaSchatten.DiagonalCutoff4


open Set Filter
open scoped Topology BigOperators
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
open HlawkaSchatten.DiagonalFailureBundle HlawkaSchatten.DiagonalRealBundle

namespace HlawkaSchatten.DiagonalCutoff4

noncomputable section






end
end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4
noncomputable section






















end
end HlawkaSchatten.DiagonalCutoff4




namespace HlawkaSchatten.DiagonalCutoff4
noncomputable section

theorem raw_pair_positive {p k A : ℝ} (hp : 1 ≤ p) (hk : 1 < k) (hA : A < 3)
    (X : Matrix3) (h : RawFrame p k A X) (i : Fin 3) : 0 < lpNorm p (pair X i) := by
  let N (j : Fin 3) := lpNorm p (X j)
  let P (j : Fin 3) := lpNorm p (pair X j)
  let T := lpNorm p (total X)
  have hd : RawLinearData k A X N P T := raw_linear_data hp X h
  change 0 < P i
  by_contra! hz
  have hi : P i = 0 := le_antisymm hz (hd.Pnonneg i)
  have ht : T = N i := by linarith only [hd.Tpair i,hd.Ntotal i,hi]
  have hn : N i < 3 := lt_of_le_of_lt ((hd.Ntotal i).trans hd.Tcap) hA
  have htotal : P 0 + P 1 + P 2 ≤ 3+N i := by
    fin_cases i
    · change P 0 = 0 at hi
      change P 0 + P 1 + P 2 ≤ 3+N 0
      linarith only [hd.sum,hi,hd.Ptriangle 1,hd.Ptriangle 2]
    · change P 1 = 0 at hi
      change P 0 + P 1 + P 2 ≤ 3+N 1
      linarith only [hd.sum,hi,hd.Ptriangle 0,hd.Ptriangle 2]
    · change P 2 = 0 at hi
      change P 0 + P 1 + P 2 ≤ 3+N 2
      linarith only [hd.sum,hi,hd.Ptriangle 0,hd.Ptriangle 1]
  have hcross := mul_le_mul_of_nonneg_left htotal (show 0 ≤ k by linarith only [hk])
  have hpos := mul_pos (sub_pos.mpr hk) (sub_pos.mpr hn)
  nlinarith only [hd.failure,ht,hcross,hpos]





end
end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4


end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4

end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4


end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4
















































































































































end HlawkaSchatten.DiagonalCutoff4
end

section

open HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
set_option Elab.async false




theorem row_code_surj (o : Fin 3 → Fin 3) (s : Fin 3 → Bool) (ho : Function.Bijective o) :
    ∃ a : Fin 48, (fun i => rowOrder a i) = o ∧ rowSign a = s := by
  revert o s
  decide




























































theorem normalize_pattern (a b : Fin 48) :
    goodPattern (startPattern a b) ∨
      ∃ (r : Fin 6) (i : Fin 409), moved a b r = representativePattern i :=
  Hlawka310.normalize_310_patterns a b


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000


theorem tripleDeficit_transform (p K : ℝ) (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (X : Matrix3) : tripleDeficit p K (transform r c s X)=tripleDeficit p K X := by
  have form (R : Matrix3) : tripleDeficit p K R=(2*K-1)*(∑ i,lpNorm p (R i))-
      K*(∑ i,lpNorm p (pair R i))+lpNorm p (total R) := by
    rw [tripleDeficit,HlawkaSchatten.DiagonalConstruction.hlawkaDeficit_eq]
    simp only [HlawkaSchatten.tripleGap,HlawkaSchatten.pairGapSum,HlawkaSchatten.pairGap,
      total_eq,pair0,pair1,pair2,Fin.sum_univ_three]
    ring
  have ht : lpNorm p (total (transform r c s X))=lpNorm p (total X) := by
    rw [total_transform,norm_transform]
  have hp (i : Fin 3) : lpNorm p (pair (transform r c s X) i)=lpNorm p (pair X (r i)) := by
    rw [pair_transform,norm_transform]
  have hr (i : Fin 3) : lpNorm p (transform r c s X i)=lpNorm p (X (r i)) := norm_transform p c s _
  rw [form,form,ht]
  simp only [hp,hr,Equiv.sum_comp r (fun i => lpNorm p (X i)),
    Equiv.sum_comp r (fun i => lpNorm p (pair X i))]




theorem positive_chart_conjugate {p k A d : ℝ} {Y : Matrix3} {o : Fin 3 → Fin 3 → Fin 3}
    (hY : PositiveOrdered p k A d Y o) (r : Equiv.Perm (Fin 3)) :
    PositiveOrdered p k A d (transform r r (fun _ => true) Y) (fun i j => r.symm (o (r i) j)) := by
  constructor
  · simpa only [beq_self_eq_true] using orderedChart_transform hY.1 r r (fun _ => true)
  · intro i; change r.symm (o (r i) 0) = i; rw [hY.2,r.symm_apply_apply]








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
















/-- The average diagonal entry of a triple. -/
noncomputable def averageDiagonal (X : Triple) : ℝ := (X 0 0 + X 1 1 + X 2 2) / 3























end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false



theorem averageOffDiagonal_transform (e : Equiv.Perm (Fin 3)) (X : Matrix3) :
    averageOffDiagonal (transform e e (fun _ => true) X)=averageOffDiagonal X := by
  have form (Y : Triple) : averageOffDiagonal Y=(∑ i,∑ j,if i=j then (0:ℝ) else Y i j)/6 := by
    simp only [averageOffDiagonal,Fin.sum_univ_three]
    norm_num [Fin.ext_iff]
    ring
  rw [form,form]
  congr 1
  calc
    (∑ i,∑ j,if i=j then (0:ℝ) else transform e e (fun _ => true) X i j) =
        ∑ i,∑ j,if e i=e j then (0:ℝ) else X (e i) (e j) := by
      simp only [transform,signValue,if_true,one_mul,e.injective.eq_iff]
    _ = ∑ i,∑ j,if e i=j then (0:ℝ) else X (e i) j := by
      apply Finset.sum_congr rfl
      intro i _
      exact Equiv.sum_comp e (fun j => if e i=j then (0:ℝ) else X (e i) j)
    _ = _ := Equiv.sum_comp e (fun i => ∑ j,if i=j then (0:ℝ) else X i j)



end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false



theorem frame310_bounds {p : ℝ} (hL : 31/10≤p) (hU : p≤16/5) :
    1<frame310K p ∧ frame310K p<cyclicConstant p ∧
    0<frame310Q p ∧ frame310Q p<1 ∧ scalarEnvelope p (frame310Q p)<cyclicConstant p ∧
    (877/1250:ℝ)*(3:ℝ)^(1/p)≤1 :=
  Hlawka310.frame_310_bounds p hL hU

theorem frame310_order {a p : ℝ} (aPositive : 0<a) (h : a≤p) :
    frame310K a≤frame310K p ∧ frame310Q p≤frame310Q a := by
  have inv := one_div_le_one_div_of_le aPositive h
  unfold frame310K frame310Q affineFrameK affineScalarQ
  constructor <;> linarith only [inv]




end HlawkaSchatten.MiddlePrimal
end

section

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 2500000






private noncomputable def pairOrbitSigned (P : PairSignMatrix) (s : Fin 3 → Fin 3 → Bool) :
    PairSignMatrix := fun i j => if s i j then P i j else -P i j

private theorem pairOrbitSigned_sameAbs (P : PairSignMatrix) (s : Fin 3 → Fin 3 → Bool) :
    pairOrbitSameAbs (pairOrbitSigned P s) P := by
  intro i j
  cases h : s i j <;> simp [pairOrbitSigned,h]

private theorem pairOrbitSigned_of_sameAbs {P Q : PairSignMatrix} (h : pairOrbitSameAbs Q P) :
    ∃ s : Fin 3 → Fin 3 → Bool, pairOrbitSigned P s=Q := by
  classical
  refine ⟨fun i j => decide (P i j=Q i j),?_⟩
  funext i j
  rcases abs_eq_abs.mp (h i j) with heq | heq
  · simp [pairOrbitSigned,heq]
  · by_cases h' : P i j=Q i j
    · simp [pairOrbitSigned,h']
    · simp [pairOrbitSigned,heq]

theorem pair_orbit_exists_minimum (p C : ℝ) (P : PairSignMatrix) :
    ∃ Q : PairSignMatrix, pairOrbitSameAbs Q P ∧
      ∀ R, pairOrbitSameAbs R P → pairOrbitCost p C Q≤pairOrbitCost p C R := by
  classical
  let cost (s : Fin 3 → Fin 3 → Bool) := pairOrbitCost p C (pairOrbitSigned P s)
  obtain ⟨s,_,h⟩ := Finset.exists_min_image Finset.univ cost Finset.univ_nonempty
  refine ⟨pairOrbitSigned P s,pairOrbitSigned_sameAbs P s,?_⟩
  intro R hR
  obtain ⟨t,rfl⟩ := pairOrbitSigned_of_sameAbs hR
  exact h t (Finset.mem_univ t)

private noncomputable def pairOrbitFlipRow (P : PairSignMatrix) (i : Fin 3) : PairSignMatrix :=
  fun j => if j=i then -P j else P j

private theorem pairOrbitFlipRow_sameAbs (P : PairSignMatrix) (i : Fin 3) :
    pairOrbitSameAbs (pairOrbitFlipRow P i) P := by
  intro j k
  by_cases h : j=i
  · simp [pairOrbitFlipRow,h]
  · simp [pairOrbitFlipRow,h]

private theorem pairOrbitFlipRow_cost (p C : ℝ) (P : PairSignMatrix) (i : Fin 3) :
    pairOrbitCost p C (pairOrbitFlipRow P i)-pairOrbitCost p C P =
      (C-1)*(lpNorm p (pairOrbitTotal P)-lpNorm p (pairOrbitRow P i)) := by
  have iCases : i=0 ∨ i=1 ∨ i=2 := by fin_cases i <;> decide
  have total : pairOrbitTotal (pairOrbitFlipRow P i)=pairOrbitRow P i := by
    rcases iCases with rfl | rfl | rfl <;> ext k <;>
      norm_num [pairOrbitTotal,pairOrbitRow,pairOrbitFlipRow,smul_eq_mul,Fin.ext_iff] <;> ring
  have row0 : pairOrbitRow (pairOrbitFlipRow P i) 0=
      if i=0 then pairOrbitTotal P else if i=1 then -pairOrbitRow P 2 else -pairOrbitRow P 1 := by
    rcases iCases with rfl | rfl | rfl <;> ext k <;>
      norm_num [pairOrbitTotal,pairOrbitRow,pairOrbitFlipRow,smul_eq_mul,Fin.ext_iff] <;> ring
  have row1 : pairOrbitRow (pairOrbitFlipRow P i) 1=
      if i=0 then -pairOrbitRow P 2 else if i=1 then pairOrbitTotal P else -pairOrbitRow P 0 := by
    rcases iCases with rfl | rfl | rfl <;> ext k <;>
      norm_num [pairOrbitTotal,pairOrbitRow,pairOrbitFlipRow,smul_eq_mul,Fin.ext_iff] <;> ring
  have row2 : pairOrbitRow (pairOrbitFlipRow P i) 2=
      if i=0 then -pairOrbitRow P 1 else if i=1 then -pairOrbitRow P 0 else pairOrbitTotal P := by
    rcases iCases with rfl | rfl | rfl <;> ext k <;>
      norm_num [pairOrbitTotal,pairOrbitRow,pairOrbitFlipRow,smul_eq_mul,Fin.ext_iff] <;> ring
  unfold pairOrbitCost
  rw [total,row0,row1,row2]
  rcases iCases with rfl | rfl | rfl <;> norm_num [lpNorm_neg,Fin.ext_iff] <;> ring

theorem pair_orbit_minimum_total_largest {p C : ℝ} (hC : 1<C) {P : PairSignMatrix}
    (minimal : ∀ Q, pairOrbitSameAbs Q P → pairOrbitCost p C P≤pairOrbitCost p C Q)
    (i : Fin 3) : lpNorm p (pairOrbitRow P i)≤lpNorm p (pairOrbitTotal P) := by
  have h := sub_nonneg.mpr (minimal _ (pairOrbitFlipRow_sameAbs P i))
  rw [pairOrbitFlipRow_cost] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (sub_pos.mpr hC))

private theorem pairOrbit_norm_eq {p : ℝ} {P Q : PairSignMatrix}
    (h : pairOrbitSameAbs P Q) (i : Fin 3) : lpNorm p (P i)=lpNorm p (Q i) := by
  unfold lpNorm
  simp only [Real.norm_eq_abs,h i]

theorem pair_orbit_cost_eq_deficit {p K : ℝ} (P : PairSignMatrix) :
    hlawkaDeficit p K (pairOrbitRow P 0) (pairOrbitRow P 1) (pairOrbitRow P 2)=
      pairOrbitCost p (2*K-1) P-K*(lpNorm p (P 0)+lpNorm p (P 1)+lpNorm p (P 2)) := by
  have hT : pairOrbitRow P 0+pairOrbitRow P 1+pairOrbitRow P 2=pairOrbitTotal P := by
    ext j
    simp [pairOrbitRow,pairOrbitTotal,smul_eq_mul]
    ring
  have h12 : pairOrbitRow P 1+pairOrbitRow P 2=P 0 := by
    ext j
    simp [pairOrbitRow,pairOrbitTotal,smul_eq_mul]
    ring
  have h02 : pairOrbitRow P 0+pairOrbitRow P 2=P 1 := by
    ext j
    simp [pairOrbitRow,pairOrbitTotal,smul_eq_mul]
    ring
  have h01 : pairOrbitRow P 0+pairOrbitRow P 1=P 2 := by
    ext j
    simp [pairOrbitRow,pairOrbitTotal,smul_eq_mul]
    ring
  unfold hlawkaDeficit pairOrbitCost
  rw [hT,h12,h02,h01]
  ring

/-- A genuine negative triple can be replaced by an absolute-pair sign minimum. -/
theorem physical_failure_pair_orbit {p K : ℝ} (hK : 1<K) (x y z : Fin 3 → ℝ)
    (hbad : hlawkaDeficit p K x y z<0) :
    ∃ P : PairSignMatrix, hlawkaDeficit p K (pairOrbitRow P 0) (pairOrbitRow P 1) (pairOrbitRow P 2)<0 ∧
      (∀ Q, pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q) ∧
      ∀ i, lpNorm p (pairOrbitRow P i)≤lpNorm p (pairOrbitTotal P) := by
  let A : PairSignMatrix := ![y+z,x+z,x+y]
  obtain ⟨P,hAbs,hmin⟩ := pair_orbit_exists_minimum p (2*K-1) A
  have hm : ∀ Q, pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q := by
    intro Q hQ
    exact hmin Q (fun i j => (hQ i j).trans (hAbs i j))
  refine ⟨P,?_,hm,pair_orbit_minimum_total_largest (by linarith only [hK]) hm⟩
  have ha0 : pairOrbitRow A 0=x := by ext j; simp [A,pairOrbitRow,pairOrbitTotal,smul_eq_mul]; ring
  have ha1 : pairOrbitRow A 1=y := by ext j; simp [A,pairOrbitRow,pairOrbitTotal,smul_eq_mul]; ring
  have ha2 : pairOrbitRow A 2=z := by ext j; simp [A,pairOrbitRow,pairOrbitTotal,smul_eq_mul]; ring
  have h := pair_orbit_cost_eq_deficit (p := p) (K := K) A
  rw [ha0,ha1,ha2] at h
  rw [pair_orbit_cost_eq_deficit,pairOrbit_norm_eq hAbs 0,pairOrbit_norm_eq hAbs 1,
    pairOrbit_norm_eq hAbs 2]
  rw [h] at hbad
  exact (sub_le_sub_right (hmin A (fun _ _ => rfl)) _).trans_lt hbad


end HlawkaSchatten.DiagonalConstruction
end

section

open scoped BigOperators

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false

theorem pairOrbitTotal_smul (c : ℝ) (P : PairSignMatrix) :
    pairOrbitTotal (c • P)=c • pairOrbitTotal P := by
  ext j
  simp only [pairOrbitTotal,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  ring

theorem pairOrbitRow_smul (c : ℝ) (P : PairSignMatrix) (i : Fin 3) :
    pairOrbitRow (c • P) i=c • pairOrbitRow P i := by
  unfold pairOrbitRow
  rw [pairOrbitTotal_smul]
  exact (smul_sub c _ _).symm

theorem pairOrbitCost_smul {p : ℝ} (hp : 0<p) (C c : ℝ) (P : PairSignMatrix) :
    pairOrbitCost p C (c • P) = |c| * pairOrbitCost p C P := by
  simp only [pairOrbitCost,pairOrbitRow_smul,pairOrbitTotal_smul,lpNorm_smul hp]
  ring

private theorem pairOrbitMin_smul {p C c : ℝ} (hp : 0<p) (hc : 0<c) {P : PairSignMatrix}
    (h : ∀ Q,pairOrbitSameAbs Q P → pairOrbitCost p C P≤pairOrbitCost p C Q) :
    ∀ R,pairOrbitSameAbs R (c • P) → pairOrbitCost p C (c • P)≤pairOrbitCost p C R := by
  intro R hR
  let Q := c⁻¹ • R
  have hAbs : pairOrbitSameAbs Q P := by
    intro i j
    have H := hR i j
    simp only [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos hc] at H
    simp only [Q,Pi.smul_apply,smul_eq_mul,abs_mul,abs_inv,abs_of_pos hc,H]
    field_simp [hc.ne']
  have hRebuild : c • Q=R := by
    dsimp [Q]
    rw [smul_smul,mul_inv_cancel₀ hc.ne',one_smul]
  rw [←hRebuild,pairOrbitCost_smul hp,pairOrbitCost_smul hp]
  exact mul_le_mul_of_nonneg_left (h Q hAbs) (abs_nonneg _)

private theorem orbitDeficit_smul {p : ℝ} (hp : 0<p) (K c : ℝ)
    (x y z : Fin 3 → ℝ) :
    hlawkaDeficit p K (c • x) (c • y) (c • z) = |c| * hlawkaDeficit p K x y z := by
  simp only [hlawkaDeficit,←smul_add,lpNorm_smul hp]
  ring

/-- An orbit-minimal strict failure can be normalized to row norm sum three. -/
theorem normalized_failure_pair_orbit {p K : ℝ} (hp : 0<p) (hK : 1<K) (x y z : Fin 3 → ℝ)
    (hFail : hlawkaDeficit p K x y z<0) :
    ∃ P : PairSignMatrix,
      (∑ i,lpNorm p (pairOrbitRow P i))=3 ∧
      hlawkaDeficit p K (pairOrbitRow P 0) (pairOrbitRow P 1) (pairOrbitRow P 2)<0 ∧
      (∀ Q, pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q) ∧
      (∀ i,lpNorm p (pairOrbitRow P i)≤lpNorm p (pairOrbitTotal P)) ∧
      1≤lpNorm p (pairOrbitTotal P) := by
  obtain ⟨P,hNeg,hMin,_⟩ := physical_failure_pair_orbit hK x y z hFail
  let S := ∑ i,lpNorm p (pairOrbitRow P i)
  have hS : 0<S := by
    by_contra! bad
    have allZero (i : Fin 3) : pairOrbitRow P i=0 := by
      by_contra nz
      have pos := lpNorm_pos hp nz
      have le : lpNorm p (pairOrbitRow P i)≤S :=
        Finset.single_le_sum (f := fun j => lpNorm p (pairOrbitRow P j))
          (fun j _ => lpNorm_nonneg p (pairOrbitRow P j)) (Finset.mem_univ i)
      exact (not_lt_of_ge (le.trans bad)) pos
    simp only [allZero,hlawkaDeficit,zero_add,lpNorm_zero hp,mul_zero,sub_zero] at hNeg
    exact (lt_irrefl 0) hNeg
  let c := (3:ℝ)/S
  have hc : 0<c := div_pos (by norm_num) hS
  let R := c • P
  have minimum := pairOrbitMin_smul (c:=c) hp hc hMin
  have largest := pair_orbit_minimum_total_largest (by linarith only [hK] : 1<2*K-1) minimum
  have normSum : (∑ i,lpNorm p (pairOrbitRow R i))=3 := by
    dsimp only [R]
    simp only [pairOrbitRow_smul,lpNorm_smul hp,abs_of_pos hc,←Finset.mul_sum]
    change c*S=3
    dsimp [c]
    field_simp [hS.ne']
  refine ⟨R,normSum,?_,minimum,largest,?_⟩
  · dsimp only [R]
    rw [pairOrbitRow_smul,pairOrbitRow_smul,pairOrbitRow_smul,orbitDeficit_smul hp,abs_of_pos hc]
    exact mul_neg_of_pos_of_neg hc hNeg
  · have H := add_le_add (add_le_add (largest 0) (largest 1)) (largest 2)
    rw [Fin.sum_univ_three] at normSum
    linarith only [H,normSum]


end HlawkaSchatten.DiagonalConstruction
end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalFailureBundle
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

theorem pairOrbit_total_eq (P : PairSignMatrix) : total (pairOrbitRow P)=pairOrbitTotal P := by
  rw [total_eq]
  ext j
  simp only [pairOrbitRow,pairOrbitTotal,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring


/-- Normalizing and ordering a strict failure keeps its absolute-pair orbit minimum. -/
theorem exists_ordered_orbit_failure_with_cap {p K k q d : ℝ} (hp : 1<p) (hK : 1<K) (hk : k≤K)
    (cap : ∀ X : Matrix3,(∑ i,lpNorm p (X i))=3 → tripleDeficit p K X<0 →
      lpNorm p (total X)≤3*q)
    (hd : 0≤d) (hD : d*(3:ℝ)^(1/p)≤1) (x y z : Fin 3 → ℝ)
    (hFail : hlawkaDeficit p K x y z<0) :
    ∃ (P : PairSignMatrix) (o : Fin 3 → Fin 3 → Fin 3) (s : Fin 3 → Fin 3 → Bool),
      OrderedChart p k (3*q) d (pairOrbitRow P) o s ∧
      tripleDeficit p K (pairOrbitRow P)<0 ∧
      ∀ Q,pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q := by
  have hp₀ := zero_lt_one.trans hp
  obtain ⟨P,hSum,hFailure,minimal,hMax,hTotal⟩ :=
    normalized_failure_pair_orbit hp₀ hK x y z hFail
  have hFailure' : tripleDeficit p K (pairOrbitRow P)<0 := hFailure
  have hCap := cap (pairOrbitRow P) hSum hFailure'
  let a := pairOrbitRow P 0
  let b := pairOrbitRow P 1
  let c := pairOrbitRow P 2
  have hSum3 : lpNorm p a+lpNorm p b+lpNorm p c=3 := by
    simpa only [a,b,c,Fin.sum_univ_three] using hSum
  have hGap := pairGapSum_nonneg hp.le a b c
  have hNeg : K*pairGapSum (lpNorm p) a b c+lpNorm p (a+b+c)<3 := by
    change hlawkaDeficit p K a b c<0 at hFailure
    rw [hlawkaDeficit_eq,tripleGap,hSum3] at hFailure
    linarith only [hFailure]
  have hFrame : RawFrame p k (3*q) (pairOrbitRow P) := by
    refine ⟨hSum,?_,?_,hCap,?_⟩
    · rw [pairOrbit_total_eq]
      exact hMax
    · rw [pairOrbit_total_eq]
      exact hTotal
    · rw [Fin.sum_univ_three,total_eq,pair0,pair1,pair2]
      change lpNorm p (a+b+c)-k*(lpNorm p (b+c)+lpNorm p (a+c)+lpNorm p (a+b))≤3-6*k
      have hMul := mul_le_mul_of_nonneg_right hk hGap
      have hWeak : k*pairGapSum (lpNorm p) a b c+lpNorm p (a+b+c)<3 := by
        linarith only [hMul,hNeg]
      dsimp only [pairGapSum,pairGap] at hWeak
      nlinarith only [hWeak,congrArg (fun s : ℝ => k*s) hSum3]
  obtain ⟨o,s,chart⟩ := exists_ordered_chart hp₀ hd hD (pairOrbitRow P) hFrame
  exact ⟨P,o,s,chart,hFailure',minimal⟩



end HlawkaSchatten.MiddlePrimal
end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

theorem pairOrbitTotal_transform (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (P : PairSignMatrix) :
    pairOrbitTotal (transform r c s P)=fun j => signValue (s j)*pairOrbitTotal P (c j) := by
  ext j
  have h := Equiv.sum_comp r (fun i => P i (c j))
  rw [Fin.sum_univ_three,Fin.sum_univ_three] at h
  simp only [pairOrbitTotal,transform,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [←mul_add,←mul_add,h]
  ring

theorem pairOrbitRow_transform (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (P : PairSignMatrix) :
    pairOrbitRow (transform r c s P)=transform r c s (pairOrbitRow P) := by
  ext i j
  simp only [pairOrbitRow,pairOrbitTotal_transform,transform,Pi.sub_apply]
  ring

theorem pairOrbitCost_transform (p C : ℝ) (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (P : PairSignMatrix) : pairOrbitCost p C (transform r c s P)=pairOrbitCost p C P := by
  have hRow (i : Fin 3) : lpNorm p (transform r c s (pairOrbitRow P) i)=lpNorm p (pairOrbitRow P (r i)) :=
    norm_transform p c s _
  have h := Equiv.sum_comp r (fun i => lpNorm p (pairOrbitRow P i))
  simp only [Fin.sum_univ_three] at h
  simp only [pairOrbitCost,pairOrbitRow_transform,pairOrbitTotal_transform,hRow,norm_transform]
  rw [h]

private theorem transform_inverse (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) (P : PairSignMatrix) :
    transform r c s (transform r.symm c.symm (fun j => s (c.symm j)) P)=P := by
  ext i j
  simp only [transform,Equiv.symm_apply_apply]
  cases s j <;> norm_num [signValue]

/-- The same physical chart relabeling transports its sign-orbit minimum. -/
theorem pairOrbitMin_transform {p C : ℝ} {P : PairSignMatrix}
    (minimal : ∀ Q, pairOrbitSameAbs Q P → pairOrbitCost p C P≤pairOrbitCost p C Q)
    (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) :
    ∀ Q,pairOrbitSameAbs Q (transform r c s P) → pairOrbitCost p C (transform r c s P)≤pairOrbitCost p C Q := by
  intro Q hQ
  let R := transform r.symm c.symm (fun j => s (c.symm j)) Q
  have hR : pairOrbitSameAbs R P := by
    intro i j
    have h := hQ (r.symm i) (c.symm j)
    simp only [transform,Equiv.apply_symm_apply,abs_mul,abs_signValue,one_mul] at h
    simpa only [R,transform,abs_mul,abs_signValue,one_mul] using h
  calc
    pairOrbitCost p C (transform r c s P) = pairOrbitCost p C P := pairOrbitCost_transform p C r c s P
    _ ≤ pairOrbitCost p C R := minimal R hR
    _ = pairOrbitCost p C (transform r c s R) := (pairOrbitCost_transform p C r c s R).symm
    _ = pairOrbitCost p C Q := by simp only [R,transform_inverse]


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000

/-- The representative-chart reduction retains the physical sign-orbit minimum. -/
theorem orbit_representative_or_positive {p K k A d : ℝ} {P : PairSignMatrix}
    {orders : Fin 3 → Fin 3 → Fin 3} {signs : Fin 3 → Fin 3 → Bool}
    (chart : OrderedChart p k A d (pairOrbitRow P) orders signs)
    (failure : tripleDeficit p K (pairOrbitRow P)<0)
    (minimal : ∀ Q,pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q) :
    (∃ Y o,PositiveOrdered p k A d Y o ∧ tripleDeficit p K Y<0) ∨
    ∃ (i : Fin 409) (R : PairSignMatrix),
      OrderedChart p k A d (pairOrbitRow R) (representativePattern i).1 (representativePattern i).2 ∧
      tripleDeficit p K (pairOrbitRow R)<0 ∧
      ∀ Q,pairOrbitSameAbs Q R → pairOrbitCost p (2*K-1) R≤pairOrbitCost p (2*K-1) Q := by
  let e := Equiv.refl (Fin 3)
  let c := Equiv.ofBijective (orders 0) (chart.permutation 0)
  let s (j : Fin 3) := signs 0 (c j)
  let U := transform e c s P
  let Y := pairOrbitRow U
  let o (i j : Fin 3) := c.symm (orders i j)
  let g (i j : Fin 3) := signs i (c j)==s j
  have hY : OrderedChart p k A d Y o g := by
    change OrderedChart p k A d (pairOrbitRow (transform e c s P)) o g
    rw [pairOrbitRow_transform]
    exact orderedChart_transform chart e c s
  have hFY : tripleDeficit p K Y<0 := by
    change tripleDeficit p K (pairOrbitRow (transform e c s P))<0
    rwa [pairOrbitRow_transform,tripleDeficit_transform]
  have minU := pairOrbitMin_transform minimal e c s
  have ho₀ (j : Fin 3) : o 0 j=j := c.symm_apply_apply j
  have hg₀ (j : Fin 3) : g 0 j=true := by simp [g,s]
  obtain ⟨a,ho₁,hg₁⟩ := row_code_surj (o 1) (g 1) (hY.permutation 1)
  obtain ⟨b,ho₂,hg₂⟩ := row_code_surj (o 2) (g 2) (hY.permutation 2)
  have hor : o=(startPattern a b).1 := by
    funext i j
    fin_cases i
    · simpa [startPattern,pattern,rowOrder,permutation3] using ho₀ j
    · exact congrFun ho₁.symm j
    · exact congrFun ho₂.symm j
  have hsign : g=(startPattern a b).2 := by
    funext i j
    fin_cases i
    · simpa [startPattern,pattern,rowSign] using hg₀ j
    · exact congrFun hg₁.symm j
    · exact congrFun hg₂.symm j
  have hY' : OrderedChart p k A d Y (startPattern a b).1 (startPattern a b).2 := by
    rwa [←hor,←hsign]
  rcases normalize_pattern a b with good | ⟨r,i,hr⟩
  · have hg (i j : Fin 3) : g i j=true := by rw [hsign]; exact good.2 i j
    have hi : Function.Injective (fun i => o i 0) := by rw [hor]; exact good.1
    let c' := Equiv.ofBijective (fun i => o i 0) hi.bijective_of_finite
    let o' (i j : Fin 3) := c'.symm (o i j)
    let Y' := transform e c' (fun _ => true) Y
    have H := orderedChart_transform hY e c' (fun _ => true)
    have positive : OrderedChart p k A d Y' o' (fun _ _ => true) := by
      simpa only [e,Y',o',Equiv.refl_apply,hg,beq_self_eq_true] using H
    left
    refine ⟨Y',o',⟨positive,fun i => c'.symm_apply_apply i⟩,?_⟩
    change tripleDeficit p K (transform e c' (fun _ => true) Y)<0
    rwa [tripleDeficit_transform]
  · let r' := permutation3 r
    let rows : Fin 3 → Fin 48 := ![0,a,b]
    let c' := rowOrder (rows (r' 0))
    let s' (j : Fin 3) := (startPattern a b).2 (r' 0) (c' j)
    let R := transform r' c' s' U
    have H : OrderedChart p k A d (transform r' c' s' Y) (moved a b r).1 (moved a b r).2 :=
      orderedChart_transform hY' r' c' s'
    rw [hr] at H
    right
    refine ⟨i,R,?_,?_,pairOrbitMin_transform minU r' c' s'⟩
    · change OrderedChart p k A d (pairOrbitRow (transform r' c' s' U)) _ _
      rw [pairOrbitRow_transform]
      exact H
    · change tripleDeficit p K (pairOrbitRow (transform r' c' s' U))<0
      rwa [pairOrbitRow_transform,tripleDeficit_transform]


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

theorem averageOffDiagonal_pos_of_positive_main_pairs {Y : Triple}
    (h : ∀ i,0<pair Y i i) : 0<averageOffDiagonal Y := by
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  simp only [pair,total_eq,Pi.sub_apply,Pi.add_apply] at h₀ h₁ h₂
  unfold averageOffDiagonal
  linarith only [h₀,h₁,h₂]




end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

theorem positive_failure_relative_box {p k A d ρ m ell u v w : ℝ}
    {X : Matrix3} {o : Fin 3 → Fin 3 → Fin 3}
    (hX : PositiveOrdered p k A d X o) (ht : SmallPairTails ρ X)
    (hFail : tripleDeficit p (cyclicConstant p) X < 0)
    (localize : ∀ (Y : Matrix3) (a : Fin 3 → Fin 3 → Fin 3),
      PositiveOrdered p k A d Y a → SmallPairTails ρ Y →
      tripleDeficit p (cyclicConstant p) Y < 0 →
      (-u*averageOffDiagonal Y≤m*Y 0 0 ∧ m*Y 0 0≤ -ell*averageOffDiagonal Y) ∧
      (v*averageOffDiagonal Y≤m*Y 0 1 ∧ m*Y 0 1≤w*averageOffDiagonal Y)) :
    (∀ i, -u*averageOffDiagonal X≤m*X i i ∧ m*X i i≤ -ell*averageOffDiagonal X) ∧
    (∀ i j, i≠j → v*averageOffDiagonal X≤m*X i j ∧ m*X i j≤w*averageOffDiagonal X) := by
  have hTail (r : Equiv.Perm (Fin 3)) : SmallPairTails ρ (transform r r (fun _ => true) X) := by
    intro i j hne
    simpa only [pair_transform,signValue,if_true,one_mul] using ht (r i) (r j) (r.injective.ne hne)
  have hFail' (r : Equiv.Perm (Fin 3)) :
      tripleDeficit p (cyclicConstant p) (transform r r (fun _ => true) X) < 0 := by
    simpa only [tripleDeficit_transform] using hFail
  constructor
  · intro i
    let r : Equiv.Perm (Fin 3) := Equiv.swap 0 i
    have H := (localize _ _ (positive_chart_conjugate hX r) (hTail r) (hFail' r)).1
    have hi : r 0=i := Equiv.swap_apply_left 0 i
    simpa only [averageOffDiagonal_transform,transform,signValue,if_true,one_mul,hi] using H
  · intro i j hne
    have images : ∀ a b : Fin 3, a≠b → ∃ n, permutation3 n 0=a ∧ permutation3 n 1=b := by
      decide +kernel
    obtain ⟨n,hi,hj⟩ := images i j hne
    have H := (localize _ _ (positive_chart_conjugate hX (permutation3 n)) (hTail _) (hFail' _)).2
    simpa only [averageOffDiagonal_transform,transform,signValue,if_true,one_mul,hi,hj] using H

theorem deficit_nonnegative_of_relative_strong_mean_box {p K m strong ell u v w : ℝ} {Y : Triple}
    (hp : 0<p) (hm : 0<m) (hs : 0<averageOffDiagonal Y)
    (hDiag : ∀ i, -u*averageOffDiagonal Y≤m*Y i i ∧ m*Y i i≤ -ell*averageOffDiagonal Y)
    (hOff : ∀ i j, i≠j → v*averageOffDiagonal Y≤m*Y i j ∧ m*Y i j≤w*averageOffDiagonal Y)
    (hStrong : m*averageDiagonal Y≤ -strong*averageOffDiagonal Y)
    (box : ∀ X : Triple, ClosedCyclicBox ell u v w X → averageOffDiagonal X=m →
      averageDiagonal X≤ -strong → 0≤tripleDeficit p K X) :
    0≤tripleDeficit p K Y := by
  let c := m / averageOffDiagonal Y
  have hc : 0<c := div_pos hm hs
  have hY : ClosedCyclicBox ell u v w (c • Y) := by
    intro i j
    have coord : (c • Y) i j = (m*Y i j)/averageOffDiagonal Y := by
      simp only [Pi.smul_apply,smul_eq_mul,c]
      ring
    rw [coord]
    by_cases he : i=j
    · subst j
      simp only [if_pos rfl, dif_pos rfl]
      exact ⟨(le_div_iff₀ hs).2 (hDiag i).1,(div_le_iff₀ hs).2 (hDiag i).2⟩
    · simp only [if_neg he]
      exact ⟨(le_div_iff₀ hs).2 (hOff i j he).1,(div_le_iff₀ hs).2 (hOff i j he).2⟩
  have hMean : averageOffDiagonal (c • Y)=m := by
    have he : averageOffDiagonal (c • Y)=c*averageOffDiagonal Y := by
      simp only [averageOffDiagonal,Pi.smul_apply,smul_eq_mul]
      ring
    rw [he]
    dsimp only [c]
    field_simp
  have hNormalizedStrong : averageDiagonal (c • Y)≤ -strong := by
    have he : averageDiagonal (c • Y)=(m*averageDiagonal Y)/averageOffDiagonal Y := by
      simp only [averageDiagonal,Pi.smul_apply,smul_eq_mul,c]
      ring
    rw [he]
    exact (div_le_iff₀ hs).2 hStrong
  have H := box (c • Y) hY hMean hNormalizedStrong
  simp only [tripleDeficit,Pi.smul_apply,HlawkaSchatten.DiagonalFailureBundle.Failure.hlawkaDeficit_smul hp,
    abs_of_pos hc] at H
  exact nonneg_of_mul_nonneg_right H hc



end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

theorem deficit_nonnegative_of_normalized_relative_box {p K m ell u v w : ℝ} {Y : Triple}
    (hp : 0<p) (hm : 0<m) (hs : 0<averageOffDiagonal Y)
    (hDiag : ∀ i, -u*averageOffDiagonal Y≤m*Y i i ∧ m*Y i i≤ -ell*averageOffDiagonal Y)
    (hOff : ∀ i j, i≠j → v*averageOffDiagonal Y≤m*Y i j ∧ m*Y i j≤w*averageOffDiagonal Y)
    (box : ∀ X : Triple, ClosedCyclicBox ell u v w X → averageOffDiagonal X=m →
      0≤tripleDeficit p K X) : 0≤tripleDeficit p K Y := by
  have mean : m*averageDiagonal Y≤ -ell*averageOffDiagonal Y := by
    unfold averageDiagonal
    linarith only [(hDiag 0).2, (hDiag 1).2, (hDiag 2).2]
  exact deficit_nonnegative_of_relative_strong_mean_box hp hm hs hDiag hOff mean
    (fun X hX hMean _ => box X hX hMean)




end HlawkaSchatten.MiddlePrimal
end

section

open scoped BigOperators
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private theorem tail_positions (i j : Fin 3) (hne : i≠j) :
    ∃ r : Fin 6,permutation3 r 0=i ∧ permutation3 r 1=j := by
  revert i j
  decide +kernel

/-- A complete 3.10-style certificate transports the finite orbit minimum into the positive box. -/
theorem real_three_of_certified_orbit_boxes {p k q d ρ m ell u v w : ℝ}
    (hp : 1<p) (hk₁ : 1<k) (hk : k≤cyclicConstant p) (hq₂ : q<1)
    (hd : 0<d) (hD : d*(3:ℝ)^(1/p)≤1) (hm : 0<m)
    (cap : ∀ X : Matrix3,(∑ i,lpNorm p (X i))=3 →
      tripleDeficit p (cyclicConstant p) X<0 → lpNorm p (total X)≤3*q)
    (adverse : ∀ (i : Fin 409) (P : PairSignMatrix),
      OrderedChart p k (3*q) d (pairOrbitRow P) (representativePattern i).1 (representativePattern i).2 →
      tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0 →
      (∀ Q,pairOrbitSameAbs Q P → pairOrbitCost p (2*cyclicConstant p-1) P≤
        pairOrbitCost p (2*cyclicConstant p-1) Q) →
      ∃ Y o,PositiveOrdered p k (3*q) d Y o ∧ tripleDeficit p (cyclicConstant p) Y<0)
    (tails : ∀ (X : Matrix3) (o : Fin 3 → Fin 3 → Fin 3),
      PositiveOrdered p k (3*q) d X o → tripleDeficit p (cyclicConstant p) X<0 →
      pair X 0 1≤ρ*pair X 0 0)
    (localize : ∀ (Y : Matrix3) (o : Fin 3 → Fin 3 → Fin 3),
      PositiveOrdered p k (3*q) d Y o → SmallPairTails ρ Y →
      tripleDeficit p (cyclicConstant p) Y<0 →
      (-u*averageOffDiagonal Y≤m*Y 0 0 ∧ m*Y 0 0≤-ell*averageOffDiagonal Y) ∧
      (v*averageOffDiagonal Y≤m*Y 0 1 ∧ m*Y 0 1≤w*averageOffDiagonal Y))
    (nonnegative : ∀ X : Triple,ClosedCyclicBox ell u v w X → averageOffDiagonal X=m →
      0≤tripleDeficit p (cyclicConstant p) X) :
    HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by
  intro x y z
  by_contra! failure
  have hFail : hlawkaDeficit p (cyclicConstant p) x y z<0 := by
    rw [HlawkaSchatten.DiagonalConstruction.hlawkaDeficit_eq]
    exact sub_neg.mpr failure
  obtain ⟨P,o,s,hX,hNeg,hMinimal⟩ :=
    exists_ordered_orbit_failure_with_cap hp (hk₁.trans_le hk) hk cap hd.le hD x y z hFail
  have hPositive : ∃ Y o,PositiveOrdered p k (3*q) d Y o ∧ tripleDeficit p (cyclicConstant p) Y<0 := by
    rcases orbit_representative_or_positive hX hNeg hMinimal with good | ⟨i,R,ordered,neg,minimal⟩
    · exact good
    · exact adverse i R ordered neg minimal
  obtain ⟨Y,o',chart,negative⟩ := hPositive
  have tail : SmallPairTails ρ Y := by
    intro i j hne
    obtain ⟨r,hi,hj⟩ := tail_positions i j hne
    have moved := tails _ _ (positive_chart_conjugate chart (permutation3 r))
      (by rwa [tripleDeficit_transform])
    simpa only [pair_transform,signValue,if_true,one_mul,hi,hj] using moved
  have hPair (i : Fin 3) : 0<pair Y i i := by
    have H := raw_pair_positive hp.le hk₁ (by linarith only [hq₂]) Y chart.1.raw i
    have hM := chart.1.main i
    simp only [signedPair,signValue,if_true,one_mul,chart.2] at hM
    exact (mul_pos hd H).trans_le hM
  have hMean := averageOffDiagonal_pos_of_positive_main_pairs hPair
  obtain ⟨hDiag,hOff⟩ := positive_failure_relative_box chart tail negative localize
  have hBound := deficit_nonnegative_of_normalized_relative_box (zero_lt_one.trans hp) hm hMean
    hDiag hOff nonnegative
  exact not_lt_of_ge hBound negative


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false



theorem relative310Box_rescale {m ell u v w : ℝ} {Y : Matrix3} (hm : 0<m)
    (bounds : RelativeCyclicBox m (m*ell) (m*u) (m*v) (m*w) Y) :
    RelativeCyclicBox 1 ell u v w Y := by
  intro i j
  have h := bounds i j
  by_cases hij : i=j
  · simp only [if_pos hij,one_mul] at h ⊢
    exact ⟨le_of_mul_le_mul_left (by nlinarith only [h.1]) hm,
      le_of_mul_le_mul_left (by nlinarith only [h.2]) hm⟩
  · simp only [if_neg hij,one_mul] at h ⊢
    exact ⟨le_of_mul_le_mul_left (by nlinarith only [h.1]) hm,
      le_of_mul_le_mul_left (by nlinarith only [h.2]) hm⟩



end HlawkaSchatten.MiddlePrimal
end

section

open scoped BigOperators
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

theorem relative310Box_in_contact_units {Y : Matrix3}
    (box : RelativeCyclicBox (41/50) (2688657/5000000) (522299/625000)
      (1681/2500) (2419/2500) Y) :
    RelativeCyclicBox 1 (65577/100000) (12739/12500) (41/50) (59/50) Y := by
  apply relative310Box_rescale (m:=41/50) (by norm_num)
  have ell : (41/50:ℝ)*(65577/100000)=2688657/5000000 := by norm_num
  have u : (41/50:ℝ)*(12739/12500)=522299/625000 := by norm_num
  have v : (41/50:ℝ)*(41/50)=1681/2500 := by norm_num
  have w : (41/50:ℝ)*(59/50)=2419/2500 := by norm_num
  rwa [ell,u,v,w]

/-- The scalar frame and fixed coordinate normalization used by the [3.10,3.20] proof. -/
theorem real_three_310_of_certificates (p : ℝ) (hpL : 31/10≤p) (hpU : p≤16/5)
    (cap : ∀ X : Matrix3,(∑ i,lpNorm p (X i))=3 →
      tripleDeficit p (cyclicConstant p) X<0 → lpNorm p (total X)≤3*frame310Q p)
    (adverse : ∀ (i : Fin 409) (P : PairSignMatrix),
      OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) (pairOrbitRow P)
        (representativePattern i).1 (representativePattern i).2 →
      tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0 →
      (∀ Q,pairOrbitSameAbs Q P → pairOrbitCost p (2*cyclicConstant p-1) P≤
        pairOrbitCost p (2*cyclicConstant p-1) Q) →
      ∃ Y o,PositiveOrdered p (frame310K p) (3*frame310Q p) (877/1250) Y o ∧
        tripleDeficit p (cyclicConstant p) Y<0)
    (tails : ∀ (X : Matrix3) (o : Fin 3 → Fin 3 → Fin 3),
      PositiveOrdered p (frame310K p) (3*frame310Q p) (877/1250) X o →
      tripleDeficit p (cyclicConstant p) X<0 → SmallPairTails (1/4) X)
    (box : ∀ (X : Matrix3) (o : Fin 3 → Fin 3 → Fin 3),
      PositiveOrdered p (frame310K p) (3*frame310Q p) (877/1250) X o →
      SmallPairTails (1/4) X → tripleDeficit p (cyclicConstant p) X<0 →
      RelativeCyclicBox (41/50) (2688657/5000000) (522299/625000) (1681/2500) (2419/2500) X)
    (contact : ∀ X : Triple,ClosedCyclicBox (65577/100000) (12739/12500) (41/50) (59/50) X →
      averageOffDiagonal X=1 → 0≤tripleDeficit p (cyclicConstant p) X) :
    HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by
  obtain ⟨hk,hK,_,hq,_,hdRoot⟩ := frame310_bounds hpL hpU
  have hp : 1<p := by linarith only [hpL]
  refine real_three_of_certified_orbit_boxes (ρ:=1/4) hp hk hK.le hq (by norm_num) hdRoot
    (by norm_num : (0:ℝ)<1) cap adverse ?_ ?_ contact
  · intro X o chart failure
    exact tails X o chart failure 0 1 (by decide)
  · intro X o chart short failure
    have H := relative310Box_in_contact_units (box X o chart short failure)
    refine ⟨?_,?_⟩
    · simpa only [if_true,one_mul] using H 0 0
    · simpa only [show (0:Fin 3)≠1 by decide,if_false,one_mul] using H 0 1


end HlawkaSchatten.MiddlePrimal
end

section
/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the original LICENSE.
Adapted from savarin/hlawka-schatten at commit 79aa498bfcf7b22bd91d771fb32ec278e2d4704b.
The source proof bodies are in Basic, WeightedConvex, ScalarBregman,
ScalarBounds, and ScalarEnvelope. This local namespace keeps the public
declaration mirrors intact.
-/

open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal.StockEnvelope

section Norm
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]

theorem lpNorm_nonneg (p : ℝ) (x : ι → E) : 0 ≤ lpNorm p x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _

theorem lpNorm_eq_piLp {p : ℝ} (hp : 0 < p) (x : ι → E) :
    lpNorm p x = ‖WithLp.toLp (ENNReal.ofReal p) x‖ := by
  rw [PiLp.norm_eq_sum (by simpa only [ENNReal.toReal_ofReal hp.le] using hp)]
  simp [lpNorm, ENNReal.toReal_ofReal hp.le]

@[simp]
theorem lpNorm_zero {p : ℝ} (hp : 0 < p) : lpNorm p (0 : ι → E) = 0 := by
  simp [lpNorm, hp.ne']

theorem lpNorm_add {p : ℝ} (hp : 1 ≤ p) (x y : ι → E) :
    lpNorm p (x + y) ≤ lpNorm p x + lpNorm p y := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  simpa only [lpNorm_eq_piLp hp0, ← WithLp.toLp_add] using
    norm_add_le (WithLp.toLp (ENNReal.ofReal p) x) (WithLp.toLp (ENNReal.ofReal p) y)

theorem lpNorm_rpow {p : ℝ} (hp : 0 < p) (x : ι → E) :
    lpNorm p x ^ p = ∑ i, ‖x i‖ ^ p := by
  unfold lpNorm
  rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  rw [one_div_mul_cancel hp.ne', Real.rpow_one]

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

theorem lpNorm_pos {p : ℝ} (hp : 0 < p) {x : ι → E} (hx : x ≠ 0) :
    0 < lpNorm p x :=
  lt_of_le_of_ne (lpNorm_nonneg p x) (Ne.symm ((lpNorm_eq_zero_iff hp x).not.mpr hx))

theorem lpNorm_smul [NormedSpace ℝ E] {p : ℝ} (hp : 0 < p)
    (c : ℝ) (x : ι → E) : lpNorm p (c • x) = |c| * lpNorm p x := by
  unfold lpNorm
  simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs,
    Real.mul_rpow (abs_nonneg c) (norm_nonneg _), ← Finset.mul_sum]
  rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) _)
    (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg (x i)) _),
    ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one]

theorem convexOn_lpNorm [NormedSpace ℝ E] {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (lpNorm p : (ι → E) → ℝ) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb _
  have hp0 := zero_lt_one.trans_le hp
  simpa only [lpNorm_smul hp0, abs_of_nonneg ha, abs_of_nonneg hb, smul_eq_mul]
    using lpNorm_add hp (a • x) (b • y)

end Norm

theorem convexOn_abs_rpow {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (fun x : ℝ ↦ |x| ^ p) := by
  have hImage : (norm : ℝ → ℝ) '' Set.univ = Set.Ici 0 := by
    ext y
    constructor
    · rintro ⟨x, -, rfl⟩
      exact norm_nonneg x
    · intro hy
      have hy' : 0 ≤ y := by simpa only [Set.mem_Ici] using hy
      exact ⟨y, Set.mem_univ y, by simp [abs_of_nonneg hy']⟩
  have hOuter : ConvexOn ℝ ((norm : ℝ → ℝ) '' Set.univ) (fun y : ℝ ↦ y ^ p) := by
    rw [hImage]
    exact convexOn_rpow hp
  have hMono : MonotoneOn (fun y : ℝ ↦ y ^ p) ((norm : ℝ → ℝ) '' Set.univ) := by
    rw [hImage]
    exact (Real.strictMonoOn_rpow_Ici_of_exponent_pos (zero_lt_one.trans_le hp)).monotoneOn
  convert hOuter.comp convexOn_univ_norm hMono using 1
  ext x
  simp only [Function.comp_apply, Real.norm_eq_abs]

private theorem weighted_jensen {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) (x y : ℝ) :
    (a + b) * f ((a * x + b * y) / (a + b)) ≤ a * f x + b * f y := by
  have h := hf.2 (Set.mem_univ x) (Set.mem_univ y)
    (div_nonneg ha hab.le) (div_nonneg hb hab.le)
    (show a / (a + b) + b / (a + b) = 1 by field_simp)
  simp only [smul_eq_mul] at h
  have he : a / (a + b) * x + b / (a + b) * y =
      (a * x + b * y) / (a + b) := by ring
  rw [he] at h
  have hm := mul_le_mul_of_nonneg_left h hab.le
  have h1 : (a + b) * (a / (a + b)) = a := mul_div_cancel₀ a hab.ne'
  have h2 : (a + b) * (b / (a + b)) = b := mul_div_cancel₀ b hab.ne'
  simpa only [mul_add, ← mul_assoc, h1, h2] using hm

private theorem convex_chord {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {x z u : ℝ} (hxz : x < z) (hxu : x ≤ u) (huz : u ≤ z) :
    (z - x) * f u ≤ (z - u) * f x + (u - x) * f z := by
  have h := weighted_jensen hf (sub_nonneg.mpr huz) (sub_nonneg.mpr hxu)
    (by linarith : 0 < (z - u) + (u - x)) x z
  have he : ((z - u) * x + (u - x) * z) / ((z - u) + (u - x)) = u := by
    apply (div_eq_iff (by linarith : (z - u) + (u - x) ≠ 0)).mpr
    ring
  rw [he] at h
  convert h using 1
  ring

private theorem two_chords {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {x z u v A B a b : ℝ} (hxz : x < z)
    (hxu : x ≤ u) (huz : u ≤ z) (hxv : x ≤ v) (hvz : v ≤ z)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hmass : A + B = a + b) (hmoment : A * u + B * v = a * x + b * z) :
    A * f u + B * f v ≤ a * f x + b * f z := by
  have hu := mul_le_mul_of_nonneg_left (convex_chord hf hxz hxu huz) hA
  have hv := mul_le_mul_of_nonneg_left (convex_chord hf hxz hxv hvz) hB
  have hleft : A * (z - u) + B * (z - v) = (z - x) * a := by
    linear_combination z * hmass - hmoment
  have hright : A * (u - x) + B * (v - x) = (z - x) * b := by
    linear_combination hmoment - x * hmass
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr hxz)).mp
  calc
    (z - x) * (A * f u + B * f v) ≤
        (A * (z - u) + B * (z - v)) * f x +
          (A * (u - x) + B * (v - x)) * f z := by nlinarith
    _ = (z - x) * (a * f x + b * f z) := by rw [hleft, hright]; ring

/-- The weighted pair-sum functional. -/
noncomputable def weightedPairs (f : ℝ → ℝ) (a b c x y z : ℝ) : ℝ :=
  (a + b) * f ((a * x + b * y) / (a + b)) +
    (a + c) * f ((a * x + c * z) / (a + c)) +
    (b + c) * f ((b * y + c * z) / (b + c))

/-- The weighted singleton and total functional. -/
noncomputable def weightedTotal (f : ℝ → ℝ) (a b c x y z : ℝ) : ℝ :=
  a * f x + b * f y + c * f z +
    (a + b + c) * f ((a * x + b * y + c * z) / (a + b + c))

private theorem weighted_convex_ordered {f : ℝ → ℝ}
    (hf : ConvexOn ℝ Set.univ f) {a b c x y z : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hxy : x ≤ y) (hyz : y ≤ z) :
    weightedPairs f a b c x y z ≤ weightedTotal f a b c x y z := by
  have hab : 0 < a + b := add_pos ha hb
  have hac : 0 < a + c := add_pos ha hc
  have hbc : 0 < b + c := add_pos hb hc
  have hS : 0 < a + b + c := add_pos hab hc
  let m := (a * x + b * y + c * z) / (a + b + c)
  have hm : (a + b + c) * m = a * x + b * y + c * z := by
    dsimp [m]
    field_simp
  have hxz := hxy.trans hyz
  rcases eq_or_lt_of_le hxz with heq | hlt
  · have hyeq : y = z := le_antisymm hyz (heq ▸ hxy)
    subst x
    subst y
    have hmean (A B : ℝ) (hAB : 0 < A + B) :
        (A * z + B * z) / (A + B) = z := by
      apply (div_eq_iff hAB.ne').mpr
      ring
    simp only [weightedPairs, weightedTotal, hmean a b hab, hmean a c hac,
      hmean b c hbc]
    have hall : (a * z + b * z + c * z) / (a + b + c) = z := by
      apply (div_eq_iff hS.ne').mpr
      ring
    rw [hall]
    ring_nf
    rfl
  have hxm : x < m := by
    apply (lt_div_iff₀ hS).mpr
    nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hxy), mul_pos hc (sub_pos.mpr hlt)]
  have hmz : m < z := by
    apply (div_lt_iff₀ hS).mpr
    nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hyz), mul_pos ha (sub_pos.mpr hlt)]
  by_cases hym : y ≤ m
  · have hmv : m ≤ (a * x + c * z) / (a + c) := by
      apply (le_div_iff₀ hac).mpr
      nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hym)]
    have hvz : (a * x + c * z) / (a + c) ≤ z := by
      apply (div_le_iff₀ hac).mpr
      nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hxz)]
    have hmw : m ≤ (b * y + c * z) / (b + c) := by
      apply (le_div_iff₀ hbc).mpr
      nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hxm.le)]
    have hwz : (b * y + c * z) / (b + c) ≤ z := by
      apply (div_le_iff₀ hbc).mpr
      nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hyz)]
    have htwo := two_chords hf hmz hmv hvz hmw hwz hac.le hbc.le
      (show (a + c) + (b + c) = (a + b + c) + c by ring)
      (show (a + c) * ((a * x + c * z) / (a + c)) +
        (b + c) * ((b * y + c * z) / (b + c)) =
          (a + b + c) * m + c * z by
        rw [mul_div_cancel₀ _ hac.ne', mul_div_cancel₀ _ hbc.ne', hm]
        ring)
    have hone := weighted_jensen hf ha.le hb.le hab x y
    dsimp only [weightedPairs, weightedTotal]
    change _ ≤ a * f x + b * f y + c * f z + (a + b + c) * f m
    linarith
  · have hmy : m ≤ y := le_of_not_ge hym
    have hxu : x ≤ (a * x + b * y) / (a + b) := by
      apply (le_div_iff₀ hab).mpr
      nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hxy)]
    have hum : (a * x + b * y) / (a + b) ≤ m := by
      apply (div_le_iff₀ hab).mpr
      nlinarith [mul_nonneg hc.le (sub_nonneg.mpr hmz.le)]
    have hxv : x ≤ (a * x + c * z) / (a + c) := by
      apply (le_div_iff₀ hac).mpr
      nlinarith [mul_nonneg hc.le (sub_nonneg.mpr hxz)]
    have hvm : (a * x + c * z) / (a + c) ≤ m := by
      apply (div_le_iff₀ hac).mpr
      nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hmy)]
    have htwo := two_chords hf hxm hxu hum hxv hvm hab.le hac.le
      (show (a + b) + (a + c) = a + (a + b + c) by ring)
      (show (a + b) * ((a * x + b * y) / (a + b)) +
        (a + c) * ((a * x + c * z) / (a + c)) =
          a * x + (a + b + c) * m by
        rw [mul_div_cancel₀ _ hab.ne', mul_div_cancel₀ _ hac.ne', hm]
        ring)
    have hone := weighted_jensen hf hb.le hc.le hbc y z
    dsimp only [weightedPairs, weightedTotal]
    change _ ≤ a * f x + b * f y + c * f z + (a + b + c) * f m
    linarith

private theorem weightedPairs_swap12 (f : ℝ → ℝ) (a b c x y z : ℝ) :
    weightedPairs f a b c x y z = weightedPairs f b a c y x z := by
  unfold weightedPairs
  ac_rfl

private theorem weightedPairs_swap23 (f : ℝ → ℝ) (a b c x y z : ℝ) :
    weightedPairs f a b c x y z = weightedPairs f a c b x z y := by
  unfold weightedPairs
  ac_rfl

private theorem weightedTotal_swap12 (f : ℝ → ℝ) (a b c x y z : ℝ) :
    weightedTotal f a b c x y z = weightedTotal f b a c y x z := by
  unfold weightedTotal
  ac_rfl

private theorem weightedTotal_swap23 (f : ℝ → ℝ) (a b c x y z : ℝ) :
    weightedTotal f a b c x y z = weightedTotal f a c b x z y := by
  unfold weightedTotal
  ac_rfl

/-- Weighted scalar Hlawka for a convex real function and positive weights. -/
theorem weighted_convex_hlawka {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (x y z : ℝ) :
    weightedPairs f a b c x y z ≤ weightedTotal f a b c x y z := by
  rcases le_total x y with hxy | hyx
  · rcases le_total y z with hyz | hzy
    · exact weighted_convex_ordered hf ha hb hc hxy hyz
    · rcases le_total x z with hxz | hzx
      · rw [weightedPairs_swap23, weightedTotal_swap23]
        exact weighted_convex_ordered hf ha hc hb hxz hzy
      · rw [weightedPairs_swap23, weightedTotal_swap23,
          weightedPairs_swap12, weightedTotal_swap12]
        exact weighted_convex_ordered hf hc ha hb hzx hxy
  · rcases le_total x z with hxz | hzx
    · rw [weightedPairs_swap12, weightedTotal_swap12]
      exact weighted_convex_ordered hf hb ha hc hyx hxz
    · rcases le_total y z with hyz | hzy
      · rw [weightedPairs_swap12, weightedTotal_swap12,
          weightedPairs_swap23, weightedTotal_swap23]
        exact weighted_convex_ordered hf hb hc ha hyz hzx
      · rw [weightedPairs_swap12, weightedTotal_swap12,
          weightedPairs_swap23, weightedTotal_swap23,
          weightedPairs_swap12, weightedTotal_swap12]
        exact weighted_convex_ordered hf hc hb ha hzy hyx

section Weighted
theorem weighted_abs_rpow_div {a : ℝ} (ha : 0 < a) (p x : ℝ) :
    a * |x / a| ^ p = |x| ^ p / a ^ (p - 1) := by
  rw [abs_div, abs_of_pos ha, Real.div_rpow (abs_nonneg x) ha.le,
    Real.rpow_sub ha, Real.rpow_one]
  field_simp

theorem rpow_div_pred {p a : ℝ} (hp : 1 < p) (ha : 0 ≤ a) :
    a ^ p / a ^ (p - 1) = a := by
  by_cases h : a = 0
  · subst a
    simp [ne_of_gt (zero_lt_one.trans hp), ne_of_gt (sub_pos.mpr hp)]
  · have ha0 := lt_of_le_of_ne ha (Ne.symm h)
    rw [Real.rpow_sub ha0, Real.rpow_one]
    field_simp

theorem weighted_scalar_power {p a b c : ℝ} (hp : 1 < p)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (x y z : ℝ) :
    |x + y| ^ p / (a + b) ^ (p - 1) +
      |x + z| ^ p / (a + c) ^ (p - 1) +
      |y + z| ^ p / (b + c) ^ (p - 1) ≤
    |x| ^ p / a ^ (p - 1) + |y| ^ p / b ^ (p - 1) + |z| ^ p / c ^ (p - 1) +
      |x + y + z| ^ p / (a + b + c) ^ (p - 1) := by
  have h := weighted_convex_hlawka (convexOn_abs_rpow hp.le) ha hb hc
    (x / a) (y / b) (z / c)
  simp only [weightedPairs, weightedTotal,
    mul_div_cancel₀ _ ha.ne', mul_div_cancel₀ _ hb.ne', mul_div_cancel₀ _ hc.ne'] at h
  simpa only [weighted_abs_rpow_div ha, weighted_abs_rpow_div hb,
    weighted_abs_rpow_div hc, weighted_abs_rpow_div (add_pos ha hb),
    weighted_abs_rpow_div (add_pos ha hc), weighted_abs_rpow_div (add_pos hb hc),
    weighted_abs_rpow_div (add_pos (add_pos ha hb) hc)] using h

variable {ι : Type*} [Fintype ι]

theorem weighted_lp_power_of_ne {p : ℝ} (hp : 1 < p) (x y z : ι → ℝ)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    lpNorm p (x + y) ^ p / (lpNorm p x + lpNorm p y) ^ (p - 1) +
      lpNorm p (x + z) ^ p / (lpNorm p x + lpNorm p z) ^ (p - 1) +
      lpNorm p (y + z) ^ p / (lpNorm p y + lpNorm p z) ^ (p - 1) ≤
    lpNorm p x + lpNorm p y + lpNorm p z +
      lpNorm p (x + y + z) ^ p / (lpNorm p x + lpNorm p y + lpNorm p z) ^ (p - 1) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦
    weighted_scalar_power hp (lpNorm_pos hp0 hx) (lpNorm_pos hp0 hy)
      (lpNorm_pos hp0 hz) (x i) (y i) (z i))
  simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← Real.norm_eq_abs] at h
  change
    (∑ i, ‖(x + y) i‖ ^ p) / (lpNorm p x + lpNorm p y) ^ (p - 1) +
      (∑ i, ‖(x + z) i‖ ^ p) / (lpNorm p x + lpNorm p z) ^ (p - 1) +
      (∑ i, ‖(y + z) i‖ ^ p) / (lpNorm p y + lpNorm p z) ^ (p - 1) ≤
    (∑ i, ‖x i‖ ^ p) / lpNorm p x ^ (p - 1) +
      (∑ i, ‖y i‖ ^ p) / lpNorm p y ^ (p - 1) +
      (∑ i, ‖z i‖ ^ p) / lpNorm p z ^ (p - 1) +
      (∑ i, ‖(x + y + z) i‖ ^ p) /
        (lpNorm p x + lpNorm p y + lpNorm p z) ^ (p - 1) at h
  simpa only [← lpNorm_rpow hp0, rpow_div_pred hp (lpNorm_nonneg p x),
    rpow_div_pred hp (lpNorm_nonneg p y), rpow_div_pred hp (lpNorm_nonneg p z)] using h

theorem weighted_mean_power_le {p : ℝ} (hp : 1 < p) (a b : ι → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 ≤ b i) (hs : ∑ i, a i = 2) :
    ((∑ i, b i) / 2) ^ p ≤ (∑ i, b i ^ p / a i ^ (p - 1)) / 2 := by
  have h := (convexOn_abs_rpow hp.le).map_sum_le (t := Finset.univ)
    (w := fun i ↦ a i / 2) (p := fun i ↦ b i / a i)
    (fun i _ ↦ div_nonneg (ha i).le (by norm_num))
    (by rw [← Finset.sum_div, hs]; norm_num) (fun _ _ ↦ Set.mem_univ _)
  simp only [smul_eq_mul] at h
  have hmean (i : ι) : a i / 2 * (b i / a i) = b i / 2 := by
    field_simp [(ha i).ne']
  have hpower (i : ι) : a i / 2 * |b i / a i| ^ p =
      (b i ^ p / a i ^ (p - 1)) / 2 := by
    calc
      _ = (a i * |b i / a i| ^ p) / 2 := by ring
      _ = _ := by rw [weighted_abs_rpow_div (ha i), abs_of_nonneg (hb i)]
  have habs : |(∑ i, b i) / 2| = (∑ i, b i) / 2 :=
    abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun i _ ↦ hb i) (by norm_num))
  simpa only [hmean, hpower, ← Finset.sum_div, habs] using h

theorem normalized_pair_sum_le {p : ℝ} (hp : 1 < p) (x y z : ι → ℝ)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hS : lpNorm p x + lpNorm p y + lpNorm p z = 1) :
    lpNorm p (x + y) + lpNorm p (x + z) + lpNorm p (y + z) ≤
      2 * scalarEnvelopeRoot p (lpNorm p (x + y + z)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  let a : Fin 3 → ℝ := ![lpNorm p x + lpNorm p y,
    lpNorm p x + lpNorm p z, lpNorm p y + lpNorm p z]
  let b : Fin 3 → ℝ := ![lpNorm p (x + y), lpNorm p (x + z), lpNorm p (y + z)]
  have ha : ∀ i, 0 < a i := by
    intro i
    fin_cases i
    · exact add_pos (lpNorm_pos hp0 hx) (lpNorm_pos hp0 hy)
    · exact add_pos (lpNorm_pos hp0 hx) (lpNorm_pos hp0 hz)
    · exact add_pos (lpNorm_pos hp0 hy) (lpNorm_pos hp0 hz)
  have hb : ∀ i, 0 ≤ b i := by
    intro i
    fin_cases i <;> exact lpNorm_nonneg p _
  have hsum : ∑ i, a i = 2 := by
    simp only [a, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linarith
  have hmean := weighted_mean_power_le hp a b ha hb hsum
  have hweighted := weighted_lp_power_of_ne hp x y z hx hy hz
  rw [hS, Real.one_rpow, div_one] at hweighted
  simp only [a, b, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hmean
  have hpow : ((lpNorm p (x + y) + lpNorm p (x + z) + lpNorm p (y + z)) / 2) ^ p ≤
      (1 + lpNorm p (x + y + z) ^ p) / 2 := by linarith
  have hbase : 0 ≤ (1 + lpNorm p (x + y + z) ^ p) / 2 :=
    div_nonneg (add_nonneg zero_le_one
      (Real.rpow_nonneg (lpNorm_nonneg p (x + y + z)) p)) (by norm_num)
  have hroot : scalarEnvelopeRoot p (lpNorm p (x + y + z)) ^ p =
      (1 + lpNorm p (x + y + z) ^ p) / 2 := by
    rw [scalarEnvelopeRoot, ← Real.rpow_mul hbase,
      one_div_mul_cancel hp0.ne', Real.rpow_one]
  rw [← hroot] at hpow
  have h := (Real.rpow_le_rpow_iff
    (div_nonneg (add_nonneg (add_nonneg (lpNorm_nonneg p (x + y))
      (lpNorm_nonneg p (x + z))) (lpNorm_nonneg p (y + z))) (by norm_num))
    (Real.rpow_nonneg hbase _) hp0).mp hpow
  change (lpNorm p (x + y) + lpNorm p (x + z) + lpNorm p (y + z)) / 2 ≤
    scalarEnvelopeRoot p (lpNorm p (x + y + z)) at h
  linarith

end Weighted

theorem scalarEnvelopeRoot_eq_lpNorm {p q : ℝ} (hq : 0 ≤ q) :
    scalarEnvelopeRoot p q = (1 / 2 : ℝ) ^ (1 / p) * lpNorm p ![1, q] := by
  simp only [scalarEnvelopeRoot, lpNorm, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Real.norm_eq_abs, abs_one, abs_of_nonneg hq, Real.one_rpow]
  rw [show (1 + q ^ p) / 2 = (1 / 2 : ℝ) * (1 + q ^ p) by ring,
    Real.mul_rpow (by norm_num) (by positivity)]

theorem convexOn_scalarEnvelopeRoot {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ (Set.Ici 0) (scalarEnvelopeRoot p) := by
  refine ⟨convex_Ici _, ?_⟩
  intro q hq r hr a b ha hb hab
  have hqr : 0 ≤ a * q + b * r := add_nonneg (mul_nonneg ha hq) (mul_nonneg hb hr)
  have heq : ![1, a * q + b * r] = a • ![1, q] + b • ![1, r] := by
    ext i
    fin_cases i <;> simp [hab]
  have h := (convexOn_lpNorm (ι := Fin 2) (E := ℝ) hp).2
    (Set.mem_univ ![1, q]) (Set.mem_univ ![1, r]) ha hb hab
  simp only [smul_eq_mul]
  rw [scalarEnvelopeRoot_eq_lpNorm hqr, scalarEnvelopeRoot_eq_lpNorm hq,
    scalarEnvelopeRoot_eq_lpNorm hr, heq]
  have hm := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (1 / p))
  simpa only [smul_eq_mul, mul_add, mul_left_comm] using hm

@[simp]
theorem scalarEnvelopeRoot_one (p : ℝ) : scalarEnvelopeRoot p 1 = 1 := by
  norm_num [scalarEnvelopeRoot]

theorem scalarEnvelopeRoot_lt_one {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (hq1 : q < 1) :
    scalarEnvelopeRoot p q < 1 := by
  have hpow : q ^ p < 1 := by
    simpa only [Real.one_rpow] using Real.rpow_lt_rpow hq hq1 hp
  have hbase : 0 ≤ (1 + q ^ p) / 2 := by positivity
  have hroot := Real.rpow_lt_rpow hbase (show (1 + q ^ p) / 2 < 1 by linarith)
    (one_div_pos.mpr hp)
  simpa only [Real.one_rpow, scalarEnvelopeRoot] using hroot

theorem scalarEnvelope_denominator_pos {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (hq1 : q < 1) :
    0 < 2 * (1 - scalarEnvelopeRoot p q) := by
  have h := scalarEnvelopeRoot_lt_one hp hq hq1
  linarith

/-- Convexity of the root makes its secant quotient nonincreasing. -/
theorem antitoneOn_scalarEnvelope {p : ℝ} (hp : 1 ≤ p) :
    AntitoneOn (scalarEnvelope p) (Set.Ico 0 1) := by
  intro r hr q hq hrq
  have hp0 := zero_lt_one.trans_le hp
  have hrne : 1 - r ≠ 0 := by linarith [hr.2]
  let a := (1 - q) / (1 - r)
  let b := (q - r) / (1 - r)
  have ha : 0 ≤ a := div_nonneg (by linarith [hq.2]) (by linarith [hr.2])
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hrq) (by linarith [hr.2])
  have hab : a + b = 1 := by dsimp [a, b]; field_simp [hrne]; ring
  have hpoint : a • r + b • (1 : ℝ) = q := by
    dsimp [a, b, smul_eq_mul]
    field_simp [hrne]
    ring
  have hconv := (convexOn_scalarEnvelopeRoot hp).2 hr.1 (show (1 : ℝ) ∈ Set.Ici 0 by norm_num)
    ha hb hab
  rw [hpoint, scalarEnvelopeRoot_one] at hconv
  simp only [smul_eq_mul] at hconv
  have hm := mul_le_mul_of_nonneg_left hconv (by linarith [hr.2] : 0 ≤ 1 - r)
  have heq : (1 - r) * (a * scalarEnvelopeRoot p r + b * 1) =
      (1 - q) * scalarEnvelopeRoot p r + (q - r) := by
    dsimp [a, b]
    field_simp [hrne]
  rw [heq] at hm
  rw [scalarEnvelope, scalarEnvelope,
    div_le_div_iff₀ (scalarEnvelope_denominator_pos hp0 hq.1 hq.2)
      (scalarEnvelope_denominator_pos hp0 hr.1 hr.2)]
  nlinarith


end HlawkaSchatten.MiddlePrimal.StockEnvelope

end

section

open scoped BigOperators
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalFailureBundle
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private theorem normalized_failure_total_lt_q_stock {p K q : ℝ} {ι : Type*} [Fintype ι]
    (hp : 1<p) (hK : 1≤K) (hq₀ : 0<q) (hq₁ : q<1)
    (hEnvelope : scalarEnvelope p q<K) (x y z : ι→ℝ)
    (hS : lpNorm p x+lpNorm p y+lpNorm p z=1)
    (hf : hlawkaDeficit p K x y z<0) : lpNorm p (x+y+z)<q := by
  have hp₀ := zero_lt_one.trans hp
  have hK₀ : 0≤K := zero_le_one.trans hK
  obtain ⟨hx,hy,hz⟩ := Failure.failure_ne_zero hp.le hK x y z hf
  have hT₀ := StockEnvelope.lpNorm_nonneg p (x+y+z)
  have hT₁ := Failure.normalized_failure_total_lt_one hp.le hK₀ x y z hS hf
  have hP := StockEnvelope.normalized_pair_sum_le hp x y z hx hy hz hS
  have hden := StockEnvelope.scalarEnvelope_denominator_pos hp₀ hT₀ hT₁
  have hgap : 2*(1-scalarEnvelopeRoot p (lpNorm p (x+y+z)))≤pairGapSum (lpNorm p) x y z := by
    dsimp only [pairGapSum,pairGap]
    linarith only [hS,hP]
  have hf' := hf
  rw [hlawkaDeficit_eq,tripleGap,hS] at hf'
  have pay := mul_le_mul_of_nonneg_left hgap hK₀
  have hratio : K<scalarEnvelope p (lpNorm p (x+y+z)) := by
    unfold scalarEnvelope
    apply (lt_div_iff₀ hden).mpr
    linarith only [pay,hf']
  by_contra! fail
  have comp := StockEnvelope.antitoneOn_scalarEnvelope hp.le
    (show q∈Set.Ico 0 1 from ⟨hq₀.le,hq₁⟩)
    (show lpNorm p (x+y+z)∈Set.Ico 0 1 from ⟨hT₀,hT₁⟩) fail
  linarith only [hratio,comp,hEnvelope]

theorem total_cap_of_normalized_failure_stock {p K q : ℝ} {X : Matrix3}
    (hp : 1<p) (hK : 1≤K) (hq₀ : 0<q) (hq₁ : q<1) (hEnvelope : scalarEnvelope p q<K)
    (hSum : (∑ i,lpNorm p (X i))=3) (hFail : tripleDeficit p K X<0) :
    lpNorm p (total X)≤3*q := by
  have hp₀ := zero_lt_one.trans hp
  let x := X 0
  let y := X 1
  let z := X 2
  have hsum : lpNorm p x+lpNorm p y+lpNorm p z=3 := by
    simpa only [Fin.sum_univ_three,x,y,z] using hSum
  have hbad : hlawkaDeficit p K x y z<0 := hFail
  have hsmall : lpNorm p ((1/3:ℝ) • x)+lpNorm p ((1/3:ℝ) • y)+lpNorm p ((1/3:ℝ) • z)=1 := by
    simp only [StockEnvelope.lpNorm_smul hp₀,abs_of_nonneg (by norm_num : (0:ℝ)≤1/3)]
    linarith only [hsum]
  have hbadSmall : hlawkaDeficit p K ((1/3:ℝ) • x) ((1/3:ℝ) • y) ((1/3:ℝ) • z)<0 := by
    rw [Failure.hlawkaDeficit_smul hp₀,abs_of_nonneg (by norm_num : (0:ℝ)≤1/3)]
    exact mul_neg_of_pos_of_neg (by norm_num) hbad
  have hT := normalized_failure_total_lt_q_stock hp hK hq₀ hq₁ hEnvelope _ _ _ hsmall hbadSmall
  rw [← smul_add,← smul_add,StockEnvelope.lpNorm_smul hp₀,abs_of_nonneg (by norm_num : (0:ℝ)≤1/3)] at hT
  rw [total_eq]
  change lpNorm p (x+y+z)≤3*q
  linarith only [hT]

/-- The actual scalar cap required by the real proof over the entire [3.10, 3.20] band. -/
theorem frame310_total_cap {p : ℝ} (hpL : 31/10≤p) (hpU : p≤16/5) (X : Matrix3)
    (hSum : (∑ i,lpNorm p (X i))=3) (hFail : tripleDeficit p (cyclicConstant p) X<0) :
    lpNorm p (total X)≤3*frame310Q p := by
  obtain ⟨oneK,Kcyc,Qpos,Qone,small,_⟩ := frame310_bounds hpL hpU
  exact total_cap_of_normalized_failure_stock (by linarith only [hpL]) (oneK.trans Kcyc).le
    Qpos Qone small hSum hFail


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

theorem real_three_310_of_geometry (p : ℝ) (hpL : 31/10≤p) (hpU : p≤16/5)
    (adverse : ∀ (i : Fin 409) (P : PairSignMatrix),
      OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) (pairOrbitRow P)
        (representativePattern i).1 (representativePattern i).2 →
      tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0 →
      (∀ Q,pairOrbitSameAbs Q P → pairOrbitCost p (2*cyclicConstant p-1) P≤
        pairOrbitCost p (2*cyclicConstant p-1) Q) →
      ∃ Y o,PositiveOrdered p (frame310K p) (3*frame310Q p) (877/1250) Y o ∧
        tripleDeficit p (cyclicConstant p) Y<0)
    (tails : ∀ (X : Matrix3) (o : Fin 3 → Fin 3 → Fin 3),
      PositiveOrdered p (frame310K p) (3*frame310Q p) (877/1250) X o →
      tripleDeficit p (cyclicConstant p) X<0 → SmallPairTails (1/4) X)
    (box : ∀ (X : Matrix3) (o : Fin 3 → Fin 3 → Fin 3),
      PositiveOrdered p (frame310K p) (3*frame310Q p) (877/1250) X o →
      SmallPairTails (1/4) X → tripleDeficit p (cyclicConstant p) X<0 →
      RelativeCyclicBox (41/50) (2688657/5000000) (522299/625000) (1681/2500) (2419/2500) X)
    (contact : ∀ X : Triple,ClosedCyclicBox (65577/100000) (12739/12500) (41/50) (59/50) X →
      averageOffDiagonal X=1 → 0≤tripleDeficit p (cyclicConstant p) X) :
    HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) :=
  real_three_310_of_certificates p hpL hpU (frame310_total_cap hpL hpU) adverse tails box contact


end HlawkaSchatten.MiddlePrimal
end

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open HlawkaSchatten.MiddlePrimal

theorem solution :
  ∀ p : ℝ, (31/10:ℝ)≤p → p≤16/5 → HlawkaSchatten.HasHlawkaConstant (HlawkaSchatten.DiagonalConstruction.lpNorm p : (Fin 3 → ℝ) → ℝ) (HlawkaSchatten.DiagonalConstruction.cyclicConstant p) := by
  intro p hL hU
  have anchor := (frame310_order (a := 31/10) (by norm_num) hL).1
  have anchorValue : frame310K (31/10) = (112769/100000 : ℝ) := by
    norm_num [frame310K, HlawkaSchatten.MiddlePrimal.affineFrameK]
  rw [anchorValue] at anchor
  have cut : HlawkaSchatten.MiddlePrimal.SmallRowCutAt p (HlawkaSchatten.DiagonalConstruction.cyclicConstant p) :=
    Hlawka310.small_row_310_exact_physical hL hU (anchor.trans (frame310_bounds hL hU).2.1.le)
  have contact := Hlawka310.moving_310_tube p hL hU
  exact real_three_310_of_geometry p hL hU
    (fun i P chart failure minimal => Hlawka310.adverse_310_all p hL hU i P chart failure cut minimal contact)
    (Hlawka310.positive_310_tails p hL hU cut)
    (Hlawka310.positive_310_box p hL hU cut) contact

theorem exactRegisteredAndStockShape :
    (∀ p : ℝ, (31/10:ℝ)≤p → p≤16/5 → HlawkaSchatten.HasHlawkaConstant (HlawkaSchatten.DiagonalConstruction.lpNorm p : (Fin 3 → ℝ) → ℝ) (HlawkaSchatten.DiagonalConstruction.cyclicConstant p)) ↔ (
    ∀ p : ℝ, (31/10:ℝ)≤p → p≤16/5 →
      HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p)) := Iff.rfl

#print axioms solution
#print axioms exactRegisteredAndStockShape
