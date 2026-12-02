-- Prove2me | solution 1 for Hlawka310.small_row_310_exact_physical
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T16:25:57.46644+00:00
-- url     : https://prove2.me/submissions/a9c23f25-f1c4-4a68-81ab-b1838375749f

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
import Definitions.hex_0b.hex_49.Def_HlawkaSchatten_DiagonalConstruction_ScalarBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_40.hex_83.Def_HlawkaSchatten_DiagonalConstruction_Localization
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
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
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Module
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Analysis.Convex.Deriv
import Theorems.hex_09.hex_e9.Thm_Hlawka310_small_row_band_0
import Theorems.hex_e0.hex_35.Thm_Hlawka310_small_row_band_1
import Theorems.hex_d1.hex_f0.Thm_Hlawka310_small_row_band_2
import Theorems.hex_bd.hex_81.Thm_Hlawka310_small_row_band_3
import Theorems.hex_17.hex_47.Thm_Hlawka310_small_row_band_4
import Theorems.hex_28.hex_20.Thm_Hlawka310_small_row_band_5
import Theorems.hex_e3.hex_7f.Thm_Hlawka310_small_row_band_6
import Theorems.hex_6f.hex_94.Thm_Hlawka310_small_row_band_7
import Theorems.hex_b4.hex_ba.Thm_Hlawka310_small_row_band_8
import Theorems.hex_39.hex_48.Thm_Hlawka310_small_row_band_9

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

/-- The coordinate `p`-norm is convex for `p ≥ 1`. -/
theorem convexOn_lpNorm [NormedSpace ℝ E] {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (lpNorm p : (ι → E) → ℝ) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb _
  have hp0 := zero_lt_one.trans_le hp
  simpa only [lpNorm_smul hp0, abs_of_nonneg ha, abs_of_nonneg hb, smul_eq_mul]
    using lpNorm_add hp (a • x) (b • y)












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












end HlawkaSchatten.DiagonalCutoff6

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











end Deficit



end HlawkaSchatten.DiagonalFailureBundle.Failure
namespace HlawkaSchatten.DiagonalFailureBundle
end HlawkaSchatten.DiagonalFailureBundle
namespace HlawkaSchatten.DiagonalCutoff8
end HlawkaSchatten.DiagonalCutoff8
namespace HlawkaSchatten.DiagonalRealBundle
end HlawkaSchatten.DiagonalRealBundle

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalRealBundle
open HlawkaSchatten.DiagonalFailureBundle
namespace HlawkaSchatten.DiagonalCutoff4



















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



/-- The `(p-1)/p`-th power of the power sum root. -/
theorem powerSum_root_pred {p : ℝ} (hp : 0 < p) (v : ι → ℝ) :
    powerSum p v ^ (1 / p - 1) = (lpNorm p v ^ (p - 1))⁻¹ := by
  rw [powerSum_eq_lpNorm_rpow hp, ← Real.rpow_mul (lpNorm_nonneg p v),
    show p * (1 / p - 1) = -(p - 1) by field_simp; ring,
    Real.rpow_neg (lpNorm_nonneg p v)]


end HlawkaSchatten.DiagonalConstruction

namespace HlawkaSchatten.DiagonalRealBundle
open HlawkaSchatten.DiagonalConstruction





end HlawkaSchatten.DiagonalRealBundle

open scoped BigOperators
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.HessianCertificate








end HlawkaSchatten.HessianCertificate
end

section

open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

theorem taylor_lower_of_derivatives {f df ddf : ℝ → ℝ} {m : ℝ}
    (h₁ : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (df t) t)
    (h₂ : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt df (ddf t) t)
    (hm : ∀ t ∈ Icc (0:ℝ) 1, m≤ddf t) :
    f 0+df 0+m/2≤f 1 := by
  let g := fun t : ℝ => f t-(f 0+df 0*t+(m/2)*t^2)
  let dg := fun t : ℝ => df t-df 0-m*t
  have hZero : (0:ℝ)∈Icc 0 1 := by norm_num
  have hOne : (1:ℝ)∈Icc 0 1 := by norm_num
  have step₁ (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt dg (ddf t-m) t := by
    have H := (((h₂ t ht).sub_const (df 0)).sub ((hasDerivAt_id t).const_mul m))
    convert H using 1 <;> first | rfl | (funext x; rfl) | simp
  have mono₁ : MonotoneOn dg (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => (step₁ t ht).continuousAt.continuousWithinAt)
      (fun t ht => (step₁ t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [(step₁ t (interior_subset ht)).deriv]
    exact sub_nonneg.mpr (hm t (interior_subset ht))
  have step₂ (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt g (dg t) t := by
    have linear := ((hasDerivAt_id t).const_mul (df 0)).const_add (f 0)
    have quadratic := ((hasDerivAt_id t).pow 2).const_mul (m/2)
    convert (h₁ t ht).sub (linear.add quadratic) using 1 <;>
      first | rfl | simp [dg]; ring
  have mono₂ : MonotoneOn g (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => (step₂ t ht).continuousAt.continuousWithinAt)
      (fun t ht => (step₂ t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht' := interior_subset ht
    rw [(step₂ t ht').deriv]
    have H := mono₁ hZero ht' ht'.1
    simpa only [dg,sub_self,mul_zero,sub_zero] using H
  have H := mono₂ hZero hOne zero_le_one
  simpa only [g,mul_zero,zero_pow (by decide : (2:ℕ)≠0),add_zero,sub_self,
    mul_one,one_pow,sub_nonneg] using H

theorem taylor_lower_of_linear_curvature {f df ddf : ℝ → ℝ} {m c : ℝ}
    (h₁ : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (df t) t)
    (h₂ : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt df (ddf t) t)
    (hm : ∀ t ∈ Icc (0:ℝ) 1, m-c*t≤ddf t) :
    f 0+df 0+m/2-c/6≤f 1 := by
  let g := fun t : ℝ => f t+(c/6)*t^3
  let dg := fun t : ℝ => df t+(c/2)*t^2
  have step₁ (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt g (dg t) t := by
    have H := (h₁ t ht).add (((hasDerivAt_id t).pow 3).const_mul (c/6))
    convert H using 1 <;> first | rfl | (norm_num [dg]; ring)
  have step₂ (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt dg (ddf t+c*t) t := by
    have H := (h₂ t ht).add (((hasDerivAt_id t).pow 2).const_mul (c/2))
    convert H using 1 <;> first | rfl | (norm_num; ring)
  have bound (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : m≤ddf t+c*t := by
    linarith only [hm t ht]
  have H := taylor_lower_of_derivatives step₁ step₂ bound
  norm_num [g,dg] at H
  linarith only [H]


end HlawkaSchatten.Threshold
end

section

open scoped BigOperators

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {ι : Type*} [Fintype ι]

theorem powerQuad_le_norm_powers {p : ℝ} (hp : 2<p) (v h : ι → ℝ) :
    powerQuad p v h≤lpNorm p v^(p-2)*lpNorm p h^2 := by
  let a : ℝ := p/(p-2)
  let b : ℝ := p/2
  have hp₀ : 0<p := by linarith only [hp]
  have hsub : 0<p-2 := by linarith only [hp]
  have hb : 1<b := by dsimp [b]; linarith only [hp]
  have conj := Real.HolderConjugate.conjExponent hb
  have e : b/(b-1)=a := by
    dsimp [a,b]
    have h' : p/2-1≠0 := by linarith only [hp]
    field_simp [h',hsub.ne'] <;> ring
  change b.HolderConjugate (b/(b-1)) at conj
  rw [e] at conj
  let f (i : ι) := |v i|^(p-2)
  let g (i : ι) := (h i)^2
  have hf (i : ι) : |f i|^a=|v i|^p := by
    dsimp [f]
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),←Real.rpow_mul (abs_nonneg _)]
    rw [show (p-2)*a=p by dsimp [a]; field_simp [hsub.ne'] <;> ring]
  have hg (i : ι) : |g i|^b=|h i|^p := by
    dsimp [g]
    rw [abs_of_nonneg (sq_nonneg _),←sq_abs,←Real.rpow_two,←Real.rpow_mul (abs_nonneg _)]
    rw [show 2*b=p by dsimp [b]; ring]
  have H := Real.inner_le_Lp_mul_Lq Finset.univ f g conj.symm
  simp_rw [hf,hg] at H
  change powerQuad p v h≤powerSum p v^(1/a)*powerSum p h^(1/b) at H
  rw [powerSum_eq_lpNorm_rpow hp₀ v,powerSum_eq_lpNorm_rpow hp₀ h,
    ←Real.rpow_mul (lpNorm_nonneg p v),←Real.rpow_mul (lpNorm_nonneg p h)] at H
  have ea : p*(1/a)=p-2 := by dsimp [a]; field_simp [hp₀.ne',hsub.ne'] <;> ring
  have eb : p*(1/b)=2 := by dsimp [b]; field_simp [hp₀.ne'] <;> ring
  simpa only [ea,eb,Real.rpow_two] using H

/-- A dimension-independent upper curvature bound for the real `p`-norm. -/
theorem normHessian_le_norm_sq_div {p : ℝ} (hp : 2<p) (v h : ι → ℝ) (hv : v≠0) :
    normHessian p v h≤(p-1)*lpNorm p h^2/lpNorm p v := by
  have hp₀ : 0<p := by linarith only [hp]
  have hn : 0<lpNorm p v := lpNorm_pos hp₀ hv
  have he : powerResidual p v h 0=powerQuad p v h := by
    rw [powerResidual_eq hp]
    ring
  have H := normHessian_le_residual hp v h hv 0
  rw [he,powerSum_root_pred hp₀] at H
  have hcoef : 0≤(p-1)*(lpNorm p v^(p-1))⁻¹ := by
    exact mul_nonneg (by linarith only [hp]) (inv_nonneg.mpr (Real.rpow_nonneg hn.le _))
  refine H.trans ((mul_le_mul_of_nonneg_left (powerQuad_le_norm_powers hp v h) hcoef).trans_eq ?_)
  have hpow : lpNorm p v^(p-1)=lpNorm p v^(p-2)*lpNorm p v := by
    calc
      _ = lpNorm p v^((p-2)+1) := by congr 1 <;> ring
      _ = _ := by rw [Real.rpow_add hn,Real.rpow_one]
  rw [hpow]
  field_simp [hn.ne',(Real.rpow_pos_of_pos hn (p-2)).ne'] <;> ring

private theorem reciprocal_chord {A B t : ℝ} (hB : 0≤B) (hAB : B<A)
    (ht₀ : 0≤t) (ht₁ : t≤1) :
    1/(A-t*B)≤1/A+(1/(A-B)-1/A)*t := by
  have ha := hB.trans_lt hAB
  have hd := sub_pos.mpr hAB
  have htd : 0<A-t*B := hd.trans_le (by linarith only [mul_le_of_le_one_left hB ht₁])
  have eq : 1/A+(1/(A-B)-1/A)*t-1/(A-t*B)=
      t*(1-t)*B^2/(A*(A-B)*(A-t*B)) := by
    have htd' : A-B*t≠0 := by simpa only [mul_comm B t] using htd.ne'
    rw [mul_comm t B]
    field_simp [ha.ne',hd.ne',htd'] <;> ring
  have ht : 0≤t*(1-t)*B^2/(A*(A-B)*(A-t*B)) := by positivity
  linarith only [eq,ht]

/-- Taylor upper bound using an affine majorant for the reciprocal norm on the line. -/
theorem lpNorm_taylor_secant_upper {p : ℝ} (hp : 2<p) (v h : ι → ℝ)
    (hh : lpNorm p h<lpNorm p v) :
    lpNorm p (v+h)≤lpNorm p v+normSlope p v h+
      (p-1)*lpNorm p h^2*(1/(3*lpNorm p v)+1/(6*(lpNorm p v-lpNorm p h))) := by
  let A := lpNorm p v
  let B := lpNorm p h
  let C := (p-1)*B^2
  have hp₁ : 1<p := by linarith only [hp]
  have hp₀ : 0<p := by linarith only [hp]
  have hB : 0≤B := lpNorm_nonneg _ _
  have hA : 0<A := hB.trans_lt hh
  have hAB : 0<A-B := sub_pos.mpr hh
  have hC : 0≤C := mul_nonneg (by linarith only [hp]) (sq_nonneg _)
  have hLo (t : ℝ) (ht : t∈Set.Icc (0:ℝ) 1) : A-t*B≤lpNorm p (v+t•h) := by
    have hTriangle := lpNorm_add hp₁.le (v+t•h) (-(t•h))
    have eq : (v+t•h)+-(t•h)=v := by abel
    rw [eq,lpNorm_neg,lpNorm_smul hp₀,abs_of_nonneg ht.1] at hTriangle
    change A≤lpNorm p (v+t•h)+t*B at hTriangle
    linarith only [hTriangle]
  have hPositive (t : ℝ) (ht : t∈Set.Icc (0:ℝ) 1) : 0<A-t*B :=
    hAB.trans_le (by linarith only [mul_le_of_le_one_left hB ht.2])
  have hNonzero (t : ℝ) (ht : t∈Set.Icc (0:ℝ) 1) : v+t•h≠0 := by
    intro eq
    have h := hLo t ht
    rw [eq,lpNorm_zero hp₀] at h
    exact (hPositive t ht).not_ge h
  have hUpper (t : ℝ) (ht : t∈Set.Icc (0:ℝ) 1) :
      normHessian p (v+t•h) h≤C/A+C*(1/(A-B)-1/A)*t := by
    have h₀ := normHessian_le_norm_sq_div hp (v+t•h) h (hNonzero t ht)
    change normHessian p (v+t•h) h≤C/lpNorm p (v+t•h) at h₀
    have hInv := (one_div_le_one_div_of_le (hPositive t ht) (hLo t ht)).trans
      (reciprocal_chord (A:=A) (B:=B) hB hh ht.1 ht.2)
    have h₁ := mul_le_mul_of_nonneg_left hInv hC
    have eq : C*(1/A+(1/(A-B)-1/A)*t)=C/A+C*(1/(A-B)-1/A)*t := by ring
    rw [eq] at h₁
    exact h₀.trans (by simpa only [div_eq_mul_inv,one_mul] using h₁)
  have H := HlawkaSchatten.Threshold.taylor_lower_of_linear_curvature
    (m:= -(C/A)) (c:=C*(1/(A-B)-1/A))
    (fun t ht => (hasDerivAt_lpNorm_line hp₁ v h t (hNonzero t ht)).neg)
    (fun t ht => (hasDerivAt_normSlope_line hp v h t (hNonzero t ht)).neg)
    (fun t ht => by linarith only [hUpper t ht])
  simp only [Pi.neg_apply,zero_smul,add_zero,one_smul] at H
  have eq : C/A/2+(C*(1/(A-B)-1/A))/6=C*(1/(3*A)+1/(6*(A-B))) := by
    field_simp [hA.ne',hAB.ne'] <;> ring
  change lpNorm p (v+h)≤A+normSlope p v h+C*(1/(3*A)+1/(6*(A-B)))
  linarith only [H,eq]


end HlawkaSchatten.DiagonalConstruction
end

section

open scoped BigOperators

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {ι : Type*} [Fintype ι]

noncomputable def signedNormPower (p x : ℝ) : ℝ := |x|^(p-2)*x

theorem normSlope_eq_normalized_signed_power {p : ℝ} (hp : 0<p)
    (v x : ι → ℝ) (hv : v≠0) :
    normSlope p v x=∑ i,signedNormPower p (v i/lpNorm p v)*x i := by
  have hn := lpNorm_pos hp hv
  have hpow : lpNorm p v^(p-1)=lpNorm p v^(p-2)*lpNorm p v := by
    calc
      _ = lpNorm p v^((p-2)+1) := by congr 1 <;> ring
      _ = _ := by rw [Real.rpow_add hn,Real.rpow_one]
  unfold normSlope powerPair
  rw [powerSum_root_pred hp,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [signedNormPower,abs_div,abs_of_pos hn,Real.div_rpow (abs_nonneg _) hn.le,hpow]
  field_simp [hn.ne',(Real.rpow_pos_of_pos hn (p-2)).ne'] <;> ring

private theorem normalized_power_sum {p : ℝ} (hp : 0<p) (v : ι → ℝ) (hv : v≠0) :
    (∑ i,|v i/lpNorm p v|^p)=1 := by
  have hn := lpNorm_pos hp hv
  simp_rw [abs_div,abs_of_pos hn,Real.div_rpow (abs_nonneg _) hn.le]
  rw [←Finset.sum_div]
  change powerSum p v/(lpNorm p v)^p=1
  rw [powerSum_eq_lpNorm_rpow hp]
  exact div_self (Real.rpow_pos_of_pos hn p).ne'

noncomputable def normalizedSlopeDifference (p k : ℝ) (w y z : ι → ℝ) (i : ι) : ℝ :=
  signedNormPower p (w i/lpNorm p w)-
    k*(signedNormPower p (y i/lpNorm p y)+signedNormPower p (z i/lpNorm p z))

/-- Summing the scalar power majorant gives the first-order norm bound. -/
theorem directional_bound_of_scalar_power {p q k L wy wz ww : ℝ}
    (hpq : q.HolderConjugate p) (hL : 0≤L) (hwgt : wy+wz+ww≤L^q)
    (w y z x : ι → ℝ) (hw : w≠0) (hy : y≠0) (hz : z≠0)
    (hScalar : ∀ i,|normalizedSlopeDifference p k w y z i|^q≤
      wy*|y i/lpNorm p y|^p+wz*|z i/lpNorm p z|^p+ww*|w i/lpNorm p w|^p) :
    -L*lpNorm p x≤normSlope p w x-k*(normSlope p y x+normSlope p z x) := by
  let E := normalizedSlopeDifference p k w y z
  have hPow : (lpNorm q E)^q≤L^q := by
    rw [←powerSum_eq_lpNorm_rpow hpq.pos]
    unfold powerSum
    refine (Finset.sum_le_sum (fun i _ => hScalar i)).trans ?_
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum]
    simp only [normalized_power_sum hpq.symm.pos y hy,normalized_power_sum hpq.symm.pos z hz,
      normalized_power_sum hpq.symm.pos w hw,mul_one]
    exact hwgt
  have hNorm := (Real.rpow_le_rpow_iff (lpNorm_nonneg q E) hL hpq.pos).mp hPow
  have holder := Real.inner_le_Lp_mul_Lq Finset.univ (-E) x hpq
  have holder' : (∑ i,(-E i)*x i)≤lpNorm q E*lpNorm p x := by
    simpa only [lpNorm,Real.norm_eq_abs,Pi.neg_apply,abs_neg] using holder
  have hMass := mul_le_mul_of_nonneg_right hNorm (lpNorm_nonneg p x)
  have hPair : (∑ i,(-E i)*x i)=-(normSlope p w x-k*(normSlope p y x+normSlope p z x)) := by
    simp only [normSlope_eq_normalized_signed_power hpq.symm.pos w x hw,
      normSlope_eq_normalized_signed_power hpq.symm.pos y x hy,
      normSlope_eq_normalized_signed_power hpq.symm.pos z x hz]
    rw [←Finset.sum_add_distrib,Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [E,normalizedSlopeDifference]
    ring
  rw [hPair] at holder'
  linarith only [holder',hMass]


end HlawkaSchatten.DiagonalConstruction
end

section

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 1800000







def SmallRowMomentBound (p q k wy wz ww u v w : ℝ) : Prop :=
  |signedNormPower p w-k*(signedNormPower p u+signedNormPower p v)|^q≤
    wy*|u|^p+wz*|v|^p+ww*|w|^p





end HlawkaSchatten.DiagonalConstruction
end

section

open scoped BigOperators
open HlawkaSchatten.Threshold

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 2500000

structure NormRatioTriangle where
  a : Fin 3 → ℚ
  b : Fin 3 → ℚ

def NormRatioTriangle.Contains (P : NormRatioTriangle) (a b : ℝ) : Prop :=
  ∃ weight : Fin 3 → ℝ, (∀ i,0≤weight i) ∧ (∑ i,weight i)=1 ∧
    a=∑ i,weight i*(P.a i:ℝ) ∧ b=∑ i,weight i*(P.b i:ℝ)













end HlawkaSchatten.DiagonalConstruction
end

section

open scoped BigOperators

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false





def NormRatioTriangle.orderedCorner (lowerSum upper : ℚ) : NormRatioTriangle :=
  ⟨![lowerSum-upper,lowerSum/2,upper],![upper,lowerSum/2,upper]⟩

theorem NormRatioTriangle.contains_orderedCorner {lowerSum upper : ℚ} {a b : ℝ}
    (h : (lowerSum:ℝ)<2*(upper:ℝ)) (hab : a≤b)
    (hUpper : b≤(upper:ℝ)) (hSum : (lowerSum:ℝ)≤a+b) :
    (NormRatioTriangle.orderedCorner lowerSum upper).Contains a b := by
  let denominator := 2*(upper:ℝ)-(lowerSum:ℝ)
  have hden : 0<denominator := by dsimp [denominator]; linarith only [h]
  refine ⟨![(b-a)/denominator,2*((upper:ℝ)-b)/denominator,
      (a+b-(lowerSum:ℝ))/denominator],?_,?_,?_,?_⟩
  · intro i
    fin_cases i
    · exact div_nonneg (sub_nonneg.mpr hab) hden.le
    · exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hUpper)) hden.le
    · exact div_nonneg (sub_nonneg.mpr hSum) hden.le
  all_goals
    simp [Fin.sum_univ_three,NormRatioTriangle.orderedCorner]
    field_simp [hden.ne']
    dsimp [denominator]
    ring


end HlawkaSchatten.DiagonalConstruction
end

section

open HlawkaSchatten

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {ι : Type*} [Fintype ι]

theorem lpNorm_tangent_lower {p : ℝ} (hp : 1<p) (v h : ι → ℝ) (hv : v≠0) :
    lpNorm p v+normSlope p v h≤lpNorm p (v+h) := by
  let f (t : ℝ) := lpNorm p (v+t•h)
  have hConv : ConvexOn ℝ Set.univ f := by
    refine ⟨convex_univ,?_⟩
    intro x _ y _ a b ha hb hab
    have combine : v+(a*x+b*y)•h=a•(v+x•h)+b•(v+y•h) := by
      ext i
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      have h := congrArg (fun u : ℝ => u*v i) hab
      nlinarith only [h]
    change lpNorm p (v+(a*x+b*y)•h)≤a*lpNorm p (v+x•h)+b*lpNorm p (v+y•h)
    rw [combine]
    exact (convexOn_lpNorm hp.le).2 (Set.mem_univ (v+x•h)) (Set.mem_univ (v+y•h)) ha hb hab
  have hDeriv : HasDerivAt f (normSlope p v h) 0 := by
    simpa only [f,zero_smul,add_zero] using
      hasDerivAt_lpNorm_line hp v h 0 (by simpa only [zero_smul,add_zero] using hv)
  have H := hConv.le_slope_of_hasDerivAt (Set.mem_univ (0:ℝ)) (Set.mem_univ (1:ℝ)) zero_lt_one hDeriv
  simp only [slope_def_field,sub_zero,div_one,f,zero_smul,one_smul,add_zero] at H
  linarith only [H]

/-- Quantitative reduction of small-row exclusion to the first-order directional estimate. -/
theorem small_row_deficit_lower_of_slope {p k γ : ℝ} (hp : 2<p) (hk : 0≤k)
    (x y z : ι → ℝ) (hPair : y+z≠0)
    (hxy : lpNorm p x<lpNorm p y) (hxz : lpNorm p x<lpNorm p z)
    (hSlope : -γ*lpNorm p x≤(2*k-1)*lpNorm p x+normSlope p (y+z) x-
      k*(normSlope p y x+normSlope p z x)) :
    (k-1)*(lpNorm p y+lpNorm p z-lpNorm p (y+z))-γ*lpNorm p x-
      k*((p-1)*lpNorm p x^2)*
        (1/(3*lpNorm p y)+1/(6*(lpNorm p y-lpNorm p x))+
          (1/(3*lpNorm p z)+1/(6*(lpNorm p z-lpNorm p x))))≤
      hlawkaDeficit p k x y z := by
  have hT := lpNorm_tangent_lower (by linarith only [hp] : 1<p) (y+z) x hPair
  have hy := mul_le_mul_of_nonneg_left (lpNorm_taylor_secant_upper hp y x hxy) hk
  have hz := mul_le_mul_of_nonneg_left (lpNorm_taylor_secant_upper hp z x hxz) hk
  have hSum : x+y+z=(y+z)+x := by abel
  rw [show y+x=x+y by abel] at hy
  rw [show z+x=x+z by abel] at hz
  rw [hlawkaDeficit_eq]
  simp only [pairGapSum,pairGap,tripleGap,hSum]
  nlinarith only [hT,hy,hz,hSlope]


end HlawkaSchatten.DiagonalConstruction
end

section

open HlawkaSchatten

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 2000000

private theorem paired_reciprocal_bound {l u a b : ℝ}
    (hl : 0<l) (ha₀ : l≤a) (ha₁ : a≤u) (hb : l+u≤a+b) :
    1/a+1/b≤1/l+1/u := by
  let c := l+u-a
  have ha := hl.trans_le ha₀
  have hu := ha.trans_le ha₁
  have hc : 0<c := hl.trans_le (by dsimp [c]; linarith only [ha₁])
  have hcb : c≤b := by dsimp [c]; linarith only [hb]
  have hden : l*u≤a*c := by
    dsimp [c]
    nlinarith only [mul_nonneg (sub_nonneg.mpr ha₀) (sub_nonneg.mpr ha₁)]
  calc
    _ ≤ 1/a+1/c := add_le_add (le_refl _) (one_div_le_one_div_of_le hc hcb)
    _ = (l+u)/(a*c) := by
      have hh : a+c=l+u := by dsimp [c]; ring
      field_simp [ha.ne',hc.ne'] <;> linarith only [hh]
    _ ≤ (l+u)/(l*u) := div_le_div_of_nonneg_left (add_nonneg hl.le hu.le) (mul_pos hl hu) hden
    _ = _ := by field_simp [hl.ne',hu.ne'] <;> ring

/-- Bound the pair of Taylor denominators from the lower norm sum and the individual upper cap. -/
theorem small_row_taylor_denominators {l u a b r R : ℝ}
    (hl : R<l) (hR : 0≤R) (hr : r≤R)
    (ha₀ : l≤a) (ha₁ : a≤u) (hb₀ : l≤b) (hSum : l+u≤a+b) :
    1/(3*a)+1/(6*(a-r))+(1/(3*b)+1/(6*(b-r)))≤
      1/(3*l)+1/(6*(l-R))+(1/(3*u)+1/(6*(u-R))) := by
  have hl₀ := hR.trans_lt hl
  have h1 := paired_reciprocal_bound hl₀ ha₀ ha₁ hSum
  have h2 := paired_reciprocal_bound (sub_pos.mpr hl)
    (sub_le_sub_right ha₀ R) (sub_le_sub_right ha₁ R)
    (show (l-R)+(u-R)≤(a-R)+(b-R) by linarith only [hSum])
  have h3 := one_div_le_one_div_of_le (sub_pos.mpr (hl.trans_le ha₀)) (sub_le_sub_left hr a)
  have h4 := one_div_le_one_div_of_le (sub_pos.mpr (hl.trans_le hb₀)) (sub_le_sub_left hr b)
  simpa only [div_mul_eq_div_div_swap] using
    (show (1/a)/3+(1/(a-r))/6+((1/b)/3+(1/(b-r))/6)≤
      (1/l)/3+(1/(l-R))/6+((1/u)/3+(1/(u-R))/6) by linarith only [h1,h2,h3,h4])

variable {ι : Type*} [Fintype ι]

local notation "k₀" => (112769/100000:ℝ)
local notation "q₀" => (401523/500000:ℝ)
local notation "r₀" => (19/500:ℝ)

/-- The raw small-row cut once the scalar directional inequality is supplied. -/
theorem small_row_310_deficit_pos_of_directional_bound {p : ℝ} (hp : 2<p) (hpU : p≤16/5)
    (x y z : ι → ℝ) (hPair : y+z≠0)
    (hyMax : lpNorm p y≤lpNorm p (x+y+z)) (hzMax : lpNorm p z≤lpNorm p (x+y+z))
    (hCap : lpNorm p (x+y+z)≤q₀*(lpNorm p x+lpNorm p y+lpNorm p z))
    (hx : lpNorm p x≤ r₀*lpNorm p (y+z))
    (hDirection : -(2*k₀-1+1/50)*lpNorm p x≤
      normSlope p (y+z) x-k₀*(normSlope p y x+normSlope p z x)) :
    0<hlawkaDeficit p k₀ x y z := by
  let S := lpNorm p (y+z)
  let U := 1+r₀
  let C := (1-r₀)/q₀-r₀
  let L := C-U
  let D := 1/(3*L)+1/(6*(L-r₀))+(1/(3*U)+1/(6*(U-r₀)))
  have hS : 0<S := lpNorm_pos (by linarith only [hp]) hPair
  have hL : r₀<L := by norm_num [L,C,U]
  have hU : r₀<U := by norm_num [U]
  have hDir : -(1/50:ℝ)*lpNorm p x≤(2*k₀-1)*lpNorm p x+
      normSlope p (y+z) x-k₀*(normSlope p y x+normSlope p z x) := by
    linarith only [hDirection]
  have hSum : x+y+z=x+(y+z) := by abel
  have hUpper : lpNorm p (x+y+z)≤lpNorm p x+S := by
    rw [hSum]
    exact lpNorm_add (by linarith only [hp]) _ _
  have hLower : S≤lpNorm p (x+y+z)+lpNorm p x := by
    have H := lpNorm_add (by linarith only [hp] : 1≤p) (x+y+z) (-x)
    rw [show (x+y+z)+ -x=y+z by abel,lpNorm_neg] at H
    exact H
  change lpNorm p x≤r₀*S at hx
  have hyU : lpNorm p y≤U*S := by dsimp [U]; linarith only [hyMax,hUpper,hx]
  have hzU : lpNorm p z≤U*S := by dsimp [U]; linarith only [hzMax,hUpper,hx]
  have hC : C*S≤lpNorm p y+lpNorm p z := by
    dsimp [C]
    linarith only [hLower,hCap,hx]
  have hyL : L*S≤lpNorm p y := by dsimp [L]; linarith only [hC,hzU]
  have hzL : L*S≤lpNorm p z := by dsimp [L]; linarith only [hC,hyU]
  have hLS := mul_lt_mul_of_pos_right hL hS
  have hEq : L*S+U*S=C*S := by dsimp [L]; ring
  have hTaylor := small_row_deficit_lower_of_slope hp (by norm_num : 0≤k₀) x y z hPair
    (hx.trans_lt (hLS.trans_le hyL)) (hx.trans_lt (hLS.trans_le hzL)) hDir
  have hDen := small_row_taylor_denominators hLS (by positivity : 0≤r₀*S) hx
    hyL hyU hzL (by rw [hEq]; exact hC)
  have hDenEq : 1/(3*(L*S))+1/(6*(L*S-r₀*S))+
      (1/(3*(U*S))+1/(6*(U*S-r₀*S)))=D/S := by
    dsimp [D]
    rw [show L*S-r₀*S=(L-r₀)*S by ring,show U*S-r₀*S=(U-r₀)*S by ring]
    simp only [←mul_assoc,div_mul_eq_div_div,←add_div]
  rw [hDenEq] at hDen
  let cost := 1/(3*lpNorm p y)+1/(6*(lpNorm p y-lpNorm p x))+
      (1/(3*lpNorm p z)+1/(6*(lpNorm p z-lpNorm p x)))
  have hD : 0<D := by dsimp [D,L,C,U]; norm_num
  have hCost : 0≤cost := by
    dsimp [cost]
    have hy := (lpNorm_nonneg p x).trans_lt (hx.trans_lt (hLS.trans_le hyL))
    have hz := (lpNorm_nonneg p x).trans_lt (hx.trans_lt (hLS.trans_le hzL))
    have hy' := sub_pos.mpr (hx.trans_lt (hLS.trans_le hyL))
    have hz' := sub_pos.mpr (hx.trans_lt (hLS.trans_le hzL))
    positivity
  change cost≤D/S at hDen
  have hSq := pow_le_pow_left₀ (lpNorm_nonneg p x) hx 2
  have hFactor : (p-1)*lpNorm p x^2≤(11/5:ℝ)*(r₀*S)^2 :=
    (mul_le_mul_of_nonneg_right (by linarith only [hpU] : p-1≤11/5) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hSq (by norm_num))
  have hPenalty : k₀*((p-1)*lpNorm p x^2)*cost≤k₀*(11/5:ℝ)*r₀^2*D*S := by
    calc
      _ ≤ k₀*((11/5:ℝ)*(r₀*S)^2)*(D/S) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hFactor (by norm_num)) hDen hCost (by positivity)
      _ = _ := by field_simp [hS.ne'] <;> ring
  have hBase : (k₀-1)*(C-1)*S≤(k₀-1)*(lpNorm p y+lpNorm p z-S) := by
    have h := mul_le_mul_of_nonneg_left hC (by norm_num : 0≤k₀-1)
    linarith only [h]
  have hMargin : (9/10000:ℝ)≤(k₀-1)*(C-1)-r₀/50-k₀*(11/5:ℝ)*r₀^2*D := by
    norm_num [C,D,L,U]
  have hMargin' := mul_le_mul_of_nonneg_right hMargin hS.le
  have hStrict : 0<(9/10000:ℝ)*S := mul_pos (by norm_num) hS
  change (k₀-1)*(lpNorm p y+lpNorm p z-S)-(1/50:ℝ)*lpNorm p x-
    k₀*((p-1)*lpNorm p x^2)*cost≤_ at hTaylor
  linarith only [hTaylor,hBase,hPenalty,hx,hMargin',hStrict]


end HlawkaSchatten.DiagonalConstruction
end

section

open HlawkaSchatten

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 2500000

local notation "k₀" => (112769/100000:ℝ)
local notation "q₀" => (401523/500000:ℝ)
local notation "r₀" => (19/500:ℝ)
local notation "strain" => (2*k₀-1+1/50)
local notation "dual(" p ")" => (1+1/(p-1:ℝ))

def smallRow310Ratios : NormRatioTriangle :=
  .orderedCorner (232871063/200761500) (519/500)

def SmallRow310MomentCertificate (p a b : ℝ) : Prop :=
  ∃ wy wz ww : ℝ, wy+wz+ww≤strain^dual(p) ∧
    ∀ u v : ℝ, SmallRowMomentBound p dual(p) k₀ wy wz ww u v (a*u+b*v)

variable {ι : Type*} [Fintype ι]

private theorem small_row_310_ordered_direction {p : ℝ} (hp : 2<p)
    (x y z : ι → ℝ) (hPair : y+z≠0)
    (hyz : lpNorm p y≤lpNorm p z)
    (hzMax : lpNorm p z≤lpNorm p (x+y+z))
    (hCap : lpNorm p (x+y+z)≤q₀*(lpNorm p x+lpNorm p y+lpNorm p z))
    (hx : lpNorm p x≤r₀*lpNorm p (y+z))
    (cert : ∀ a b : ℝ, smallRow310Ratios.Contains a b → SmallRow310MomentCertificate p a b) :
    -strain*lpNorm p x≤normSlope p (y+z) x-k₀*(normSlope p y x+normSlope p z x) := by
  let S := lpNorm p (y+z)
  let a := lpNorm p y/S
  let b := lpNorm p z/S
  have hp₁ : 1≤p := by linarith only [hp]
  have hp₀ : 0<p := by linarith only [hp]
  have hS : 0<S := lpNorm_pos hp₀ hPair
  have hUpper : lpNorm p (x+y+z)≤lpNorm p x+S := by
    rw [show x+y+z=x+(y+z) by abel]
    exact lpNorm_add hp₁ _ _
  have hLower : S≤lpNorm p (x+y+z)+lpNorm p x := by
    have H := lpNorm_add hp₁ (x+y+z) (-x)
    rw [show (x+y+z)+ -x=y+z by abel,lpNorm_neg] at H
    exact H
  change lpNorm p x≤r₀*S at hx
  have hb : b≤519/500 := by
    apply (div_le_iff₀ hS).mpr
    linarith only [hzMax,hUpper,hx]
  have hC : (232871063/200761500:ℝ)*S≤lpNorm p y+lpNorm p z := by
    linarith only [hLower,hCap,hx]
  have hab : (232871063/200761500:ℝ)≤a+b := by
    dsimp [a,b]
    rw [←add_div]
    exact (le_div_iff₀ hS).mpr hC
  have ha : a≤b := div_le_div_of_nonneg_right hyz hS.le
  obtain ⟨wy,wz,ww,hW,hAll⟩ := cert a b (NormRatioTriangle.contains_orderedCorner
    (by norm_num : ((232871063/200761500:ℚ):ℝ)<2*((519/500:ℚ):ℝ)) ha
    (by simpa using hb) (by simpa using hab))
  have ha₀ : 0<a := by linarith only [hb,hab]
  have hb₀ : 0<b := ha₀.trans_le ha
  have hy : y≠0 := by
    intro h
    simp [a,h,lpNorm_zero hp₀] at ha₀
  have hz : z≠0 := by
    intro h
    simp [b,h,lpNorm_zero hp₀] at hb₀
  have hNy : 0<lpNorm p y := lpNorm_pos hp₀ hy
  have hNz : 0<lpNorm p z := lpNorm_pos hp₀ hz
  have dualConj : dual(p).HolderConjugate p := by
    apply Real.HolderTriple.symm
    apply (Real.holderConjugate_iff_eq_conjExponent (by linarith only [hp])).mpr
    field_simp [show p-1≠0 by linarith only [hp]]
    ring
  apply directional_bound_of_scalar_power dualConj (by norm_num : 0≤strain) hW
    (y+z) y z x hPair hy hz
  intro i
  have H := hAll (y i/lpNorm p y) (z i/lpNorm p z)
  have coordinate : a*(y i/lpNorm p y)+b*(z i/lpNorm p z)=(y+z) i/S := by
    dsimp [a,b]
    field_simp [hS.ne',hNy.ne',hNz.ne']
  rw [coordinate] at H
  exact H

/-- Turn the whole normalized moment certificate into the strict raw small-row cut. -/
theorem small_row_310_physical_cut {p K : ℝ} (hp : 2<p) (hpU : p≤16/5) (hK : k₀≤K)
    (x y z : ι → ℝ) (hPair : y+z≠0)
    (hyMax : lpNorm p y≤lpNorm p (x+y+z)) (hzMax : lpNorm p z≤lpNorm p (x+y+z))
    (hCap : lpNorm p (x+y+z)≤q₀*(lpNorm p x+lpNorm p y+lpNorm p z))
    (hx : lpNorm p x≤r₀*lpNorm p (y+z))
    (cert : ∀ a b : ℝ, smallRow310Ratios.Contains a b → SmallRow310MomentCertificate p a b) :
    0<hlawkaDeficit p K x y z := by
  have dir : -strain*lpNorm p x≤normSlope p (y+z) x-k₀*(normSlope p y x+normSlope p z x) := by
    rcases le_total (lpNorm p y) (lpNorm p z) with h | h
    · exact small_row_310_ordered_direction hp x y z hPair h hzMax hCap hx cert
    · have hSum : x+z+y=x+y+z := by abel
      have hCap' : lpNorm p (x+z+y)≤q₀*(lpNorm p x+lpNorm p z+lpNorm p y) := by
        rw [hSum,show lpNorm p x+lpNorm p z+lpNorm p y=lpNorm p x+lpNorm p y+lpNorm p z by ring]
        exact hCap
      have hD := small_row_310_ordered_direction hp x z y (by simpa only [add_comm] using hPair)
        h (by rwa [hSum]) hCap' (by simpa only [add_comm] using hx) cert
      simpa only [add_comm z y,add_comm (normSlope p z x) (normSlope p y x)] using hD
  have hResult := small_row_310_deficit_pos_of_directional_bound hp hpU x y z hPair hyMax hzMax hCap hx dir
  have hp₁ : 1≤p := by linarith only [hp]
  have hMargin : 0≤2*(lpNorm p x+lpNorm p y+lpNorm p z)-
      (lpNorm p (x+y)+lpNorm p (x+z)+lpNorm p (y+z)) := by
    linarith only [lpNorm_add hp₁ x y,lpNorm_add hp₁ x z,lpNorm_add hp₁ y z]
  have hDelta : 0≤(K-k₀)*(2*(lpNorm p x+lpNorm p y+lpNorm p z)-
      (lpNorm p (x+y)+lpNorm p (x+z)+lpNorm p (y+z))) := mul_nonneg (sub_nonneg.mpr hK) hMargin
  unfold hlawkaDeficit at hResult ⊢
  nlinarith only [hResult,hDelta]


end HlawkaSchatten.DiagonalConstruction
end

namespace HlawkaSchatten.DiagonalConstruction

private theorem physicalJoinMoment (p a b : ℝ) (hpL : (31/10:ℝ)≤p) (hpU : p≤16/5)
    (h : smallRow310Ratios.Contains a b) : SmallRow310MomentCertificate p a b := by
  by_cases high0 : p≤(((311/100:ℚ)):ℝ)
  · refine Hlawka310.small_row_band_0 p a b ?_ ?_ h
    · push_cast
      linarith only [hpL]
    · push_cast
      linarith only [high0]
  by_cases high1 : p≤(((78/25:ℚ)):ℝ)
  · refine Hlawka310.small_row_band_1 p a b ?_ ?_ h
    · push_cast
      linarith only [high0]
    · push_cast
      linarith only [high1]
  by_cases high2 : p≤(((313/100:ℚ)):ℝ)
  · refine Hlawka310.small_row_band_2 p a b ?_ ?_ h
    · push_cast
      linarith only [high1]
    · push_cast
      linarith only [high2]
  by_cases high3 : p≤(((157/50:ℚ)):ℝ)
  · refine Hlawka310.small_row_band_3 p a b ?_ ?_ h
    · push_cast
      linarith only [high2]
    · push_cast
      linarith only [high3]
  by_cases high4 : p≤(((63/20:ℚ)):ℝ)
  · refine Hlawka310.small_row_band_4 p a b ?_ ?_ h
    · push_cast
      linarith only [high3]
    · push_cast
      linarith only [high4]
  by_cases high5 : p≤(((79/25:ℚ)):ℝ)
  · refine Hlawka310.small_row_band_5 p a b ?_ ?_ h
    · push_cast
      linarith only [high4]
    · push_cast
      linarith only [high5]
  by_cases high6 : p≤(((317/100:ℚ)):ℝ)
  · refine Hlawka310.small_row_band_6 p a b ?_ ?_ h
    · push_cast
      linarith only [high5]
    · push_cast
      linarith only [high6]
  by_cases high7 : p≤(((159/50:ℚ)):ℝ)
  · refine Hlawka310.small_row_band_7 p a b ?_ ?_ h
    · push_cast
      linarith only [high6]
    · push_cast
      linarith only [high7]
  by_cases high8 : p≤(((319/100:ℚ)):ℝ)
  · refine Hlawka310.small_row_band_8 p a b ?_ ?_ h
    · push_cast
      linarith only [high7]
    · push_cast
      linarith only [high8]
  refine Hlawka310.small_row_band_9 p a b ?_ ?_ h
  · push_cast
    linarith only [high8]
  · push_cast
    linarith only [hpU]

end HlawkaSchatten.DiagonalConstruction

theorem solution :
  ∀ {ι : Type*} [Fintype ι] {p K : ℝ},
    (31/10:ℝ)≤p → p≤16/5 → (112769/100000:ℝ)≤K →
    ∀ x y z : ι → ℝ, y+z≠0 →
      HlawkaSchatten.DiagonalConstruction.lpNorm p y≤HlawkaSchatten.DiagonalConstruction.lpNorm p (x+y+z) →
      HlawkaSchatten.DiagonalConstruction.lpNorm p z≤HlawkaSchatten.DiagonalConstruction.lpNorm p (x+y+z) →
      HlawkaSchatten.DiagonalConstruction.lpNorm p (x+y+z)≤(401523/500000)*(
        HlawkaSchatten.DiagonalConstruction.lpNorm p x+HlawkaSchatten.DiagonalConstruction.lpNorm p y+HlawkaSchatten.DiagonalConstruction.lpNorm p z) →
      HlawkaSchatten.DiagonalConstruction.lpNorm p x≤(19/500)*HlawkaSchatten.DiagonalConstruction.lpNorm p (y+z) →
      0<HlawkaSchatten.DiagonalConstruction.hlawkaDeficit p K x y z := by
  intro ι _ p K hpL hpU hK x y z hPair hyMax hzMax hCap hx
  exact HlawkaSchatten.DiagonalConstruction.small_row_310_physical_cut
    ((show (2:ℝ)<31/10 by norm_num).trans_le hpL) hpU hK x y z hPair hyMax hzMax hCap hx
    (fun a b h => HlawkaSchatten.DiagonalConstruction.physicalJoinMoment p a b hpL hpU h)

#print axioms solution
