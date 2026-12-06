-- Prove2me | solution 1 for Hlawka290.bridge_pair_95
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-05T17:55:05.12692+00:00
-- url     : https://prove2.me/submissions/31e3c4f7-9aac-40c8-a875-1f570d2f5b7f

import Definitions.hex_17.hex_66.Def_Hlawka300BridgeAdverseCommon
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
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Module
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Rat.BigOperators

set_option Elab.async false

section
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold Set

namespace HlawkaSchatten.MiddlePrimal

set_option maxHeartbeats 14000000
set_option maxRecDepth 12000
set_option Elab.async false

private theorem localReplay414_anchorFacts :
    (27331/25000 : ℝ)<cyclicRatio (3 : ℝ) (8753/10000 : ℝ) ∧
    scalarEnvelope (3 : ℝ) (841767/1000000 : ℝ)<cyclicRatio (3 : ℝ) (8753/10000 : ℝ) ∧
    (693361/1000000 : ℝ)*(3:ℝ)^(1/(3 : ℝ))≤1 := by
  let v0 : ℝ := (3 : ℝ)
  have h0 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (8753/10000 : ℝ)
  have h6 : (⟨(8753/10000:ℚ), (8753/10000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (8753/10000:ℚ)
  let v8 : ℝ := (1247/10000 : ℝ)
  have h8 : (⟨(1247/10000:ℚ), (1247/10000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1247/10000:ℚ)
  let v10 : ℝ := (11247/10000 : ℝ)
  have h10 : (⟨(11247/10000:ℚ), (11247/10000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11247/10000:ℚ)
  let v12 : ℝ := 1/v0
  have h12 : (⟨(1/3:ℚ), (1/3:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h0 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (841767/1000000 : ℝ)
  have h14 : (⟨(841767/1000000:ℚ), (841767/1000000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (841767/1000000:ℚ)
  let v16 : ℝ := v6 ^ v0
  have h16 : (⟨(6706111737769/10000000000000:ℚ), (1676527934443/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8753/10000:ℚ) (6706111737769,6706111737772)) (right:=powerIntervalFromScaled (8753/10000:ℚ) (6706111737769,6706111737772)) h6 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v8 ^ v0
  have h18 : (⟨(19390962229/10000000000000:ℚ), (2423870279/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1247/10000:ℚ) (19390962229,19390962232)) (right:=powerIntervalFromScaled (1247/10000:ℚ) (19390962229,19390962232)) h8 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 ^ v0
  have h20 : (⟨(79999999999999/10000000000000:ℚ), (40000000000001/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (79999999999999,80000000000002)) (right:=powerIntervalFromScaled (2:ℚ) (79999999999999,80000000000002)) h4 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 ^ v0
  have h22 : (⟨(1491130648213/2500000000000:ℚ), (1192904518571/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (841767/1000000:ℚ) (5964522592852,5964522592855)) (right:=powerIntervalFromScaled (841767/1000000:ℚ) (5964522592852,5964522592855)) h14 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v16 + v4
  have h24 : (⟨(26706111737769/10000000000000:ℚ), (6676527934443/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_add h16 h4) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v4 * v18
  have h26 : (⟨(19390962229/5000000000000:ℚ), (2423870279/625000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 + v20
  have h28 : (⟨(80038781924457/10000000000000:ℚ), (40019390962233/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_add h26 h20) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v2 + v22
  have h30 : (⟨(3991130648213/2500000000000:ℚ), (3192904518571/2000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_add h2 h22) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v30 / v4
  have h32 : (⟨(3991130648213/5000000000000:ℚ), (1995565324107/2500000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v24 ^ v12
  have h34 : (⟨(1734257442461/1250000000000:ℚ), (3468514884923/2500000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26706111737769/10000000000000:ℚ) (13874059539688,13874059539691)) (right:=powerIntervalFromScaled (6676527934443/2500000000000:ℚ) (13874059539689,13874059539692)) h24 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v28 ^ v12
  have h36 : (⟨(10001615652471/5000000000000:ℚ), (10001615652473/5000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (80038781924457/10000000000000:ℚ) (20003231304942,20003231304945)) (right:=powerIntervalFromScaled (40019390962233/5000000000000:ℚ) (20003231304943,20003231304946)) h28 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v32 ^ v12
  have h38 : (⟨(72471181841/78125000000:ℚ), (2319077818913/2500000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3991130648213/5000000000000:ℚ) (9276311275648,9276311275651)) (right:=powerIntervalFromScaled (1995565324107/2500000000000:ℚ) (9276311275649,9276311275652)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 / v34
  have h40 : (⟨(14417720529247/10000000000000:ℚ), (2883544105851/2000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h36 h34 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v0 ^ v12
  have h42 : (⟨(14422495703073/10000000000000:ℚ), (3605623925769/2500000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14422495703073,14422495703076)) (right:=powerIntervalFromScaled (3:ℚ) (14422495703073,14422495703076)) h0 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v42 * v10
  have h44 : (⟨(8110490458623/5000000000000:ℚ), (64883923669/40000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h42 h10) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v0
  have h46 : (⟨(2703496819541/5000000000000:ℚ), (1351748409771/2500000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h0 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v46 / v34
  have h48 : (⟨(974299127017/2500000000000:ℚ), (3897196508071/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h34 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 - v40
  have h50 : (⟨(1116455894149/2000000000000:ℚ), (5582279470753/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 h40) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v2 - v38
  have h52 : (⟨(180922181087/2500000000000:ℚ), (5653818159/78125000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h38) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v2 - v48
  have h54 : (⟨(6102803491929/10000000000000:ℚ), (1525700872983/2500000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v50
  have h56 : (⟨(683278614487/625000000000:ℚ), (5466228915907/5000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h50 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v14
  have h58 : (⟨(158233/1000000:ℚ), (158233/1000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h14) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v4 * v52
  have h60 : (⟨(180922181087/1250000000000:ℚ), (5653818159/39062500000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h52) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v58 / v60
  have h62 : (⟨(10932393629711/10000000000000:ℚ), (10932393629773/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h58 h60 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h56Lo : (683278614487/625000000000 : ℝ)≤v56 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h56.1
  have h62Hi : v62≤(10932393629773/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h62.2
  have h42Hi : v42≤(3605623925769/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h42.2
  rw [cyclicRatio_eq_normalized (by norm_num : (0:ℝ)<(8753/10000 : ℝ))]
  refine ⟨?_,?_,?_⟩
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num] using ((by norm_num : (27331/25000 : ℝ)<(683278614487/625000000000 : ℝ)).trans_le h56Lo)
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num] using (h62Hi.trans_lt ((by norm_num : (10932393629773/10000000000000 : ℝ)<(683278614487/625000000000 : ℝ)).trans_le h56Lo))
  · have H := mul_le_mul_of_nonneg_left h42Hi (by norm_num : (0:ℝ)≤(693361/1000000 : ℝ))
    exact H.trans (by norm_num)
private theorem localReplay414_rateCell0 (p : ℝ) (ha : (3 : ℝ)≤p) (hb : p≤(31/10 : ℝ)) :
    0<affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (0 : ℝ) p ∧ normalizedCyclicB p (8753/10000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (0 : ℝ) p)<1 ∧
    (0 : ℝ)≤scaledCyclicExponentRate p (8753/10000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (0 : ℝ) p) (0 : ℝ)≤scaledCyclicExponentRate p (8753/10000 : ℝ) := by
  have hpI : (⟨(3:ℚ), (31/10:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (8753/10000 : ℝ)
  have h6 : (⟨(8753/10000:ℚ), (8753/10000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (8753/10000:ℚ)
  let v8 : ℝ := (1247/10000 : ℝ)
  have h8 : (⟨(1247/10000:ℚ), (1247/10000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1247/10000:ℚ)
  let v10 : ℝ := (11247/10000 : ℝ)
  have h10 : (⟨(11247/10000:ℚ), (11247/10000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11247/10000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(10/31:ℚ), (1/3:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (841767/1000000 : ℝ)
  have h14 : (⟨(841767/1000000:ℚ), (841767/1000000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (841767/1000000:ℚ)
  let v16 : ℝ := (0 : ℝ)
  have h16 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v18 : ℝ := (1/3 : ℝ)
  have h18 : (⟨(1/3:ℚ), (1/3:ℚ)⟩ : RatInterval).Contains v18 := by simpa [v18,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/3:ℚ)
  let v20 : ℝ := v18 - v12
  have h20 : (⟨(0:ℚ), (1/93:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v16 * v20
  have h22 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v14 - v22
  have h24 : (⟨(841767/1000000:ℚ), (841767/1000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v6 ^ p
  have h26 : (⟨(132347723033/200000000000:ℚ), (1676527934443/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8753/10000:ℚ) (6617386151650,6706111737772)) (right:=powerIntervalFromScaled (8753/10000:ℚ) (6617386151650,6706111737772)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v8 ^ p
  have h28 : (⟨(15746571363/10000000000000:ℚ), (2423870279/1250000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1247/10000:ℚ) (15746571363,19390962232)) (right:=powerIntervalFromScaled (1247/10000:ℚ) (15746571363,19390962232)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v2 ^ p
  have h30 : (⟨(79999999999999/10000000000000:ℚ), (17148375400581/2000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (79999999999999,85741877002905)) (right:=powerIntervalFromScaled (2:ℚ) (79999999999999,85741877002905)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 ^ p
  have h32 : (⟨(732832785509/1250000000000:ℚ), (1192904518571/2000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (841767/1000000:ℚ) (5862662284072,5964522592855)) (right:=powerIntervalFromScaled (841767/1000000:ℚ) (5862662284072,5964522592855)) h24 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v26 + v2
  have h34 : (⟨(532347723033/200000000000:ℚ), (6676527934443/2500000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_add h26 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v2 * v28
  have h36 : (⟨(15746571363/5000000000000:ℚ), (2423870279/625000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v36 + v30
  have h38 : (⟨(3201259725709/400000000000:ℚ), (85780658927369/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h36 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v0 + v32
  have h40 : (⟨(1982832785509/1250000000000:ℚ), (3192904518571/2000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h32) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v40 / v2
  have h42 : (⟨(1982832785509/2500000000000:ℚ), (1995565324107/2500000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h40 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v34 ^ v12
  have h44 : (⟨(13713557464379/10000000000000:ℚ), (3468514884923/2500000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (532347723033/200000000000:ℚ) (13713557464379,13858677919320)) (right:=powerIntervalFromScaled (6676527934443/2500000000000:ℚ) (13728286767736,13874059539692)) h34 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v38 ^ v12
  have h46 : (⟨(4890063501793/2500000000000:ℚ), (5117640814427/2500000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3201259725709/400000000000:ℚ) (19560254007172,20002624084256)) (right:=powerIntervalFromScaled (85780658927369/10000000000000:ℚ) (20002917683291,20470563257708)) h38 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v42 ^ v12
  have h48 : (⟨(9256540255831/10000000000000:ℚ), (9298817464971/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1982832785509/2500000000000:ℚ) (9256540255831,9279637139087)) (right:=powerIntervalFromScaled (1995565324107/2500000000000:ℚ) (9276311275649,9298817464971)) h42 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v46 / v44
  have h50 : (⟨(14098435970533/10000000000000:ℚ), (7463622517673/5000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v4 ^ v12
  have h52 : (⟨(14253124614263/10000000000000:ℚ), (3605623925769/2500000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14253124614263,14422495703076)) (right:=powerIntervalFromScaled (3:ℚ) (14253124614263,14422495703076)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 * v10
  have h54 : (⟨(16030489253661/10000000000000:ℚ), (64883923669/40000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h52 h10) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v4
  have h56 : (⟨(5343496417887/10000000000000:ℚ), (1351748409771/2500000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v56 / v44
  have h58 : (⟨(962857410731/2500000000000:ℚ), (1971404448893/5000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v2 - v50
  have h60 : (⟨(2536377482327/5000000000000:ℚ), (5901564029467/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v0 - v48
  have h62 : (⟨(701182535029/10000000000000:ℚ), (743459744169/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h48) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := Real.log v6
  have h64 : (⟨(-665942971219/5000000000000:ℚ), (-1331885942437/10000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_log_of_witnesses h6 ⟨8753, 5000, -1⟩ ⟨8753, 5000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := v26 * v64
  have h66 : (⟨(-223294398799/2500000000000:ℚ), (-176272071821/2000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := p * v66
  have h68 : (⟨(-692212636277/2500000000000:ℚ), (-528816215463/2000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h66) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v68 / v34
  have h70 : (⟨(-130030167563/1250000000000:ℚ), (-990065908237/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h68 h34 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := Real.log v34
  have h72 : (⟨(4894897620021/5000000000000:ℚ), (9823073502541/10000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_log_of_witnesses h34 ⟨532347723033, 400000000000, 1⟩ ⟨6676527934443, 5000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v70 - v72
  have h74 : (⟨(-2172662968609/2000000000000:ℚ), (-10779861148279/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h70 h72) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := Real.log v8
  have h76 : (⟨(-10409222131481/5000000000000:ℚ), (-20818444262961/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_log_of_witnesses h8 ⟨1247, 625, -4⟩ ⟨1247, 625, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v28 * v76
  have h78 : (⟨(-10092241661/2500000000000:ℚ), (-1311276473/400000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v2 * v78
  have h80 : (⟨(-10092241661/1250000000000:ℚ), (-1311276473/200000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h78) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := Real.log v2
  have h82 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 * v82
  have h84 : (⟨(55451774444791/10000000000000:ℚ), (29715870150243/5000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v80 + v84
  have h86 : (⟨(55371036511503/10000000000000:ℚ), (14841544119209/2500000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_add h80 h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := p * v86
  have h88 : (⟨(166113109534509/10000000000000:ℚ), (11502196692387/625000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h86) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := v88 / v38
  have h90 : (⟨(19364867513451/10000000000000:ℚ), (11497670470173/5000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h88 h38 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := Real.log v38
  have h92 : (⟨(2599793910623/1250000000000:ℚ), (1074604233831/500000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_log_of_witnesses h38 ⟨3201259725709, 3200000000000, 3⟩ ⟨85780658927369, 80000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := v90 - v92
  have h94 : (⟨(-2127217163169/10000000000000:ℚ), (1098494827681/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h90 h92) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := Real.log v4
  have h96 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v96 + v74
  have h98 : (⟨(30702010909/2500000000000:ℚ), (206261738403/10000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_add h96 h74) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v58 * v98
  have h100 : (⟨(11824663491/2500000000000:ℚ), (16265012349/2000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h98) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v100 * v60
  have h102 : (⟨(23993448171/10000000000000:ℚ), (47994505909/10000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h100 h60) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v0 - v58
  have h104 : (⟨(3028595551107/5000000000000:ℚ), (1537142589269/2500000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h58) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v104 * v50
  have h106 : (⟨(133432688931/156250000000:ℚ), (4589060816857/5000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h50) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v94 - v74
  have h108 : (⟨(865264398511/1000000000000:ℚ), (13060304498407/10000000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h94 h74) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v106 * v108
  have h110 : (⟨(7389091541093/10000000000000:ℚ), (11986906325973/10000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h106 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v102 + v110
  have h112 : (⟨(463317811829/625000000000:ℚ), (6017450415941/5000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_add h102 h110) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v60 * v60
  have h114 : (⟨(1286642146571/5000000000000:ℚ), (348284579939/1000000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := v112 / v114
  have h116 : (⟨(851382509161/400000000000:ℚ), (5846080077489/1250000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h112 h114 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := Real.log v24
  have h118 : (⟨(-1722520251247/10000000000000:ℚ), (-861260125623/5000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_log_of_witnesses h24 ⟨841767, 500000, -1⟩ ⟨841767, 500000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := v32 * v118
  have h120 : (⟨(-513700547761/5000000000000:ℚ), (-1009855451053/10000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h32 h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p * v120
  have h122 : (⟨(-3184943396119/10000000000000:ℚ), (-3029566353159/10000000000000:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h120) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := p - v0
  have h124 : (⟨(2:ℚ), (21/10:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v24 ^ v124
  have h126 : (⟨(6964709098921/10000000000000:ℚ), (1771429205723/2500000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (841767/1000000:ℚ) (6964709098921,7085716822892)) (right:=powerIntervalFromScaled (841767/1000000:ℚ) (6964709098921,7085716822892)) h24 h124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v16 * v126
  have h128 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v122 - v128
  have h130 : (⟨(-3184943396119/10000000000000:ℚ), (-3029566353159/10000000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h122 h128) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v2 * v42
  have h132 : (⟨(1982832785509/1250000000000:ℚ), (1995565324107/1250000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h42) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := v130 / v132
  have h134 : (⟨(-2007823995167/10000000000000:ℚ), (-47442169591/250000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h130 h132 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := Real.log v42
  have h136 : (⟨(-463528419783/2000000000000:ℚ), (-281704188993/1250000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_log_of_witnesses h42 ⟨1982832785509, 1250000000000, -1⟩ ⟨1995565324107, 1250000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v134 - v136
  have h138 : (⟨(245809516777/10000000000000:ℚ), (16798212611/400000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h134 h136) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v16 * v62
  have h140 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h62) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v0 - v24
  have h142 : (⟨(158233/1000000:ℚ), (158233/1000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h24) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v48
  have h144 : (⟨(14646901343/100000000000:ℚ), (294275956787/2000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h48) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v144 * v138
  have h146 : (⟨(18001738707/5000000000000:ℚ), (30895688053/5000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h144 h138) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v140 + v146
  have h148 : (⟨(18001738707/5000000000000:ℚ), (30895688053/5000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_add h140 h146) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v62 * v62
  have h150 : (⟨(24582847371/5000000000000:ℚ), (690915489/125000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h62 h62) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v2 * v150
  have h152 : (⟨(24582847371/2500000000000:ℚ), (690915489/62500000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h150) (by decide +kernel) (by decide +kernel)
  let v154 : ℝ := v148 / v152
  have h154 : (⟨(814215839057/2500000000000:ℚ), (314199648913/500000000000:ℚ)⟩ : RatInterval).Contains v154 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h148 h152 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h24Lo : (841767/1000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  have h50Hi : v50≤(7463622517673/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h50.2
  have h48Hi : v48≤(9298817464971/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h116Lo : (851382509161/400000000000 : ℝ)≤v116 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h116.1
  have h154Hi : v154≤(314199648913/500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h154.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(841767/1000000 : ℝ)).trans_le h24Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h50Hi.trans_lt (by norm_num : (7463622517673/5000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (9298817464971/10000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using ((by norm_num : (0 : ℝ)≤(851382509161/400000000000 : ℝ)).trans h116Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h154Hi.trans ((by norm_num : (314199648913/500000000000 : ℝ)≤(851382509161/400000000000 : ℝ)).trans h116Lo))
theorem affine_scalar_bandLower300Small3d1To31d10 (p : ℝ) (ha : (3 : ℝ)≤p) (hb : p≤(31/10 : ℝ)) :
    1<affineFrameK (3 : ℝ) (27331/25000 : ℝ) (0 : ℝ) p ∧ affineFrameK (3 : ℝ) (27331/25000 : ℝ) (0 : ℝ) p<cyclicConstant p ∧
    0<affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (0 : ℝ) p ∧ affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (0 : ℝ) p<1 ∧ scalarEnvelope p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (0 : ℝ) p)<cyclicConstant p ∧
    (693361/1000000 : ℝ)*(3:ℝ)^(1/p)≤1 := by
  have hRates : ∀ x ∈ Icc (3 : ℝ) (31/10 : ℝ),
      0<affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (0 : ℝ) x ∧
      normalizedCyclicB x (8753/10000 : ℝ)<2 ∧
      scalarEnvelopeRoot x (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (0 : ℝ) x)<1 ∧
      (0 : ℝ)≤scaledCyclicExponentRate x (8753/10000 : ℝ) ∧
      scaledEnvelopeExponentRate x (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (0 : ℝ) x) (0 : ℝ)≤
        scaledCyclicExponentRate x (8753/10000 : ℝ) := by
    intro x hx
    exact localReplay414_rateCell0 x hx.1 hx.2
  obtain ⟨hK,hE⟩ := affine_frame_scalar_bounds_of_rates (by norm_num) (by norm_num) (by norm_num)
    ⟨ha,hb⟩ localReplay414_anchorFacts.1 localReplay414_anchorFacts.2.1 hRates
  have hInv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<(3 : ℝ)) ha
  have hChange := sub_nonneg.mpr hInv
  have hQ := (hRates p ⟨ha,hb⟩).1
  have hPow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) hInv
  refine ⟨?_,hK,hQ,?_,hE,?_⟩
  · unfold affineFrameK
    linarith only [hChange]
  · unfold affineScalarQ
    linarith only [hChange]
  · exact (mul_le_mul_of_nonneg_left hPow (by norm_num : (0:ℝ)≤(693361/1000000 : ℝ))).trans localReplay414_anchorFacts.2.2

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay450_supportWords : Array ℕ := #[615784905087653585104949596032450195677019223238941790349858825266693360247820579464972015917593136193390158911635923940906829674089493602300554162642911544901384234868194313546543047238958414844504356062244418883733266094614052461776092017667632243200759583603209300331764979280743751877613826885725175716920345967090344773667491668489712277288744912415337754635086279076694117123064088327742852121430240997601174,
  655123130548949717312198343948306144269960770884631897245693395943308677739852217408339479884080165359693456318326703992870352859731888091923609473173324992522167977744664043822362253495335559274954104809681182055141419779099870215198784167484329030482924590708504614939584235041644648700282824228740449738699129287525506145766468430644215624398629112116503285173059475293089552200615469797227541952097651226106564,
  407588937781015961826841969246395342301636216888719959604307596068920303043388599197938994089835029898455464138560239331180318683001581542929010768683699016190758036689538108884230885717545285824421813135078177491582966013854768164043822833238295002782857402257717588008073898141200720445838808162146713219478752777095694112356301745260771431012856111603996661354449229989079012418443712559040916275387390552689922,
  51430850814695141121974786306499468284110530613292919061707238641013623426489744052825525695303091761054540629323544197824954602074560963355545621551090815]

private def localReplay450_model : ClippedChartReplay 64 54 14 0 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![0,1,2],![1,2,0]],![![true,true,true],![true,false,false],![true,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (31/21:ℚ) localReplay450_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(51814396473/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9434026652953/10000000000000:ℚ),(617787743521/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9703209677687/10000000000000:ℚ),(348604718787/2500000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(10772173450161/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7121851197247/10000000000000:ℚ),(1639283959007/2500000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2050406932893/2500000000000:ℚ),(2198791383689/5000000000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(3/8:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(385181622357/400000000000:ℚ),(422273837549/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(3/8:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1226235697303/1250000000000:ℚ),(4838576361/50000000000:ℚ),(83550496187/1875000000000:ℚ)⟩⟩,⟨⟨(3/8:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9489857876213/10000000000000:ℚ),(113820154881/625000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7792179692861/10000000000000:ℚ),(1630149639/3125000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8711550119403/10000000000000:ℚ),(844434497929/2500000000000:ℚ),(1017316715621/7500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5781194206019/10000000000000:ℚ),(5463659407171/7500000000000:ℚ),(1017316715621/7500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(718178295591/1000000000000:ℚ),(1058091317/1953125000:ℚ),(14586281633/80000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(527343750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(527343750001/10000000000000:ℚ),(527343750001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(527343750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(527343750001/10000000000000:ℚ),(527343750001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(527343750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(527343750001/10000000000000:ℚ),(527343750001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def localReplay450_tree : ScopedClippedTree 54 14 :=
  .split 0 false
  (.split 2 false
  (.split 1 true
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1198246466003835772620955492916937685550932157467325663563687764239459725160981796174596326863680959280814405390338178221224158243198761152809314621241564267644582718145480531961967612922741297897325274127419187646202236569546023077031424639762688 (-888058886975833942473/250000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(948928811/7626505000:ℚ),(-6677576189/7626505000:ℚ),(948928811/7626505000:ℚ),(0:ℚ),(-1/5:ℚ),(0:ℚ),(1016801/7626505:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 894283673640576064542833346924879019856688654466804623470217772016771990422271192199569097214546235570659825480645600965197186143028682920265283851063702624960713213747854845312800124094151397623967135621866494218717328816537827991320812453757184 (-2693186828365909473878244219/762650500000000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1680050256396688837682304268677916558748796899104183027159751553130039795450354781971976118745139196813681722457608134233694834519728709238974874581475249441927509069276440250522204848266177911299416926530051004777472769349716415739643477805613312 (-1738517412726100530051/500000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 461049518048300669611256592460676041913967275422363984825891413608538420991793442033058023315954569189035599619643881165489617853545535070539059755136488422904049104144508671800256163951356430670122648806908513464508922454294232240678202514473216 (-271437718137521161027175211/76265050000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 866269183112743324446062658418819919015056211928668039126807602177288030840893647472412516288260398964527923719161593576081510181049423552264732089657177689587414989838972340779892514529141211818382680217186224309904248383455846517698718226841856 (-13841730550789825483/3906250000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1190750159153121909592675599014415753130468773825659028126889453541797120981311329482387805747742013694706570480194928485318461074256540328846450214446479711834047407839428067004655461319234688377777417481180078032330661576872340472558878502813952 (-271336661563387874967040689/76265050000000000000000000:ℚ) true))))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1243692917450550186859684385798698520044837080016483694791972477763077113084524484806871030008384159684657405248157011264006473909567693348522555785394522000358518918296817779087506422666138177604420780317892808281389817671949925076998867060904192 (-2692678613782144850593515063/762650500000000000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(45561923/305060200:ℚ),(-259498277/305060200:ℚ),(45561923/305060200:ℚ),(0:ℚ),(-1/10:ℚ),(0:ℚ),(-46699/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1856322447749359172607320918859323833838686708257612732051651921736972073041781293500065144895294547152492184548010598064342366429102328965634153206501282740907009896352580277586916505979269915966401977102013716008950935829014163828581099824902405 (-2690594440520810055193449081/762650500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(45561923/305060200:ℚ),(-259498277/305060200:ℚ),(45561923/305060200:ℚ),(0:ℚ),(-1/10:ℚ),(0:ℚ),(-46699/15253010:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(948928811/7626505000:ℚ),(-6677576189/7626505000:ℚ),(948928811/7626505000:ℚ),(0:ℚ),(-1/5:ℚ),(0:ℚ),(1016801/7626505:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 1711525498509048839511561640025175154492222292656941154321660817598789437294557623527504012586585902968783172026770769777021457436626691798878282872043615004190842197067488730597388717837213430547143837594276353611303864081558889136374598100963594 (-1775607025154351755337/500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(45561923/305060200:ℚ),(-259498277/305060200:ℚ),(45561923/305060200:ℚ),(0:ℚ),(-1/10:ℚ),(0:ℚ),(-46699/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2286483221720567122443784690635556438066073496228881409062205190023142684810349681862466803852073783649227924788434010148775311069708359921504792781643362643424585615257893975242830749043016768539104050616713931463508299816598905769605925845889292 (-1349146376658924977191428579/381325250000000000000000000:ℚ) true))))

private theorem localReplay450_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay450_model.capPower j) (localReplay450_model.caps j) (3:ℚ) := by
  decide +kernel

private def localReplay450_directCaps : Array ℕ := #[21748369215310071972911, 1401376236628003251240, 285085000440733372411400, 1430950820962579441008, 249519137570611720427932, 15266392531064459799687, 38394376332825175902444, 265135982010255535265451, 686006480670245902988, 2986391186131908113078, 253473280186844422066076, 22578132940397665262122, 292820743985192638276070, 53738789786070281525341, 123002498303972652515, 228687174903595790678, 629493147883344456475884, 17920255424983056270603, 4716097523576923228851, 689287548619265735827157, 21976935901939582485224, 463811267116180360063941, 27798703359940337636435, 508285898808148578884390, 627548649955519839627634, 537566459254790335277244, 30496124961542466856974, 29399354330618501796407, 90705235326421751037458, 557534274164883251947551, 39085498821514850138982, 32822504387886816697663, 29510791396685245600934, 117824418370732443508428, 640992784061906944561237, 8588418816108126953266, 8259872176461860513750, 227489680874735309962555, 494513344496930594018, 605770275359908585418, 247670031304060070705350, 624143156077249869984387, 25599291977343133245687, 33968493879152110064067, 64772590682773401977031, 59213256095423068047557, 78972945807811666282763, 361004824867612606768809, 41112172166269945355006, 1790231976825194838761107, 70795978216676974070973, 145580500278711454790429, 386092252978281755766345, 392893642874578328731521]

private def localReplay450_directCoeff (j : Fin 54) (i : Fin 3) : ℤ :=
  let code := localReplay450_supportWords[j.val/16]! >>> (86*(j.val%16))
  (((code >>> (2+28*i.val)) % (2^28)):ℤ)-100000000

private def localReplay450_directUpper (j : Fin 54) (i : Fin 3) : ℕ :=
  (localReplay450_directCaps[j.val]! >>> (27*i.val)) % (2^27)

private abbrev localReplay450_directValid (j : Fin 54) : Prop :=
  (∀ i : Fin 3, (localReplay450_directCoeff j i).natAbs≤100000000 ∧
    (localReplay450_directCoeff j i).natAbs^31≤(100000000:ℕ)^10*(localReplay450_directUpper j i)^21) ∧
  localReplay450_directUpper j 0 + localReplay450_directUpper j 1 + localReplay450_directUpper j 2≤100000000

private def localReplay450_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤54) (j : Fin n) :
    Fin 54 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay450_supportThrough32 : ∀ j : Fin 32,localReplay450_directValid (localReplay450_supportIndex 0 (by decide) j) := by
  decide +kernel

private theorem localReplay450_supportThrough54 : ∀ j : Fin 22,localReplay450_directValid (localReplay450_supportIndex 32 (by decide) j) := by
  decide +kernel

private theorem localReplay450_support_checked : ∀ j,localReplay450_directValid j := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay450_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay450_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h54 : j.val<54
  · let offset : Fin 22 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay450_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay450_supportThrough54 offset
    rwa [atIndex] at valid
  omega

private def localReplay450_packedTree0 : ScopedClippedTree 54 14 :=
  .split 1 true
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1198246466003835772620955492916937685550932157467325663563687764239459725160981796174596326863680959280814405390338178221224158243198761152809314621241564267644582718145480531961967612922741297897325274127419187646202236569546023077031424639762688 (-888058886975833942473/250000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(948928811/7626505000:ℚ),(-6677576189/7626505000:ℚ),(948928811/7626505000:ℚ),(0:ℚ),(-1/5:ℚ),(0:ℚ),(1016801/7626505:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 894283673640576064542833346924879019856688654466804623470217772016771990422271192199569097214546235570659825480645600965197186143028682920265283851063702624960713213747854845312800124094151397623967135621866494218717328816537827991320812453757184 (-2693186828365909473878244219/762650500000000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1680050256396688837682304268677916558748796899104183027159751553130039795450354781971976118745139196813681722457608134233694834519728709238974874581475249441927509069276440250522204848266177911299416926530051004777472769349716415739643477805613312 (-1738517412726100530051/500000000000000000000:ℚ) true))

private theorem localReplay450_packedTree0OK : localReplay450_packedTree0.check localReplay450_model ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 2 false false)=true := by
  decide +kernel

private def localReplay450_packedTree1 : ScopedClippedTree 54 14 :=
  .split 1 true
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 461049518048300669611256592460676041913967275422363984825891413608538420991793442033058023315954569189035599619643881165489617853545535070539059755136488422904049104144508671800256163951356430670122648806908513464508922454294232240678202514473216 (-271437718137521161027175211/76265050000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 866269183112743324446062658418819919015056211928668039126807602177288030840893647472412516288260398964527923719161593576081510181049423552264732089657177689587414989838972340779892514529141211818382680217186224309904248383455846517698718226841856 (-13841730550789825483/3906250000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1190750159153121909592675599014415753130468773825659028126889453541797120981311329482387805747742013694706570480194928485318461074256540328846450214446479711834047407839428067004655461319234688377777417481180078032330661576872340472558878502813952 (-271336661563387874967040689/76265050000000000000000000:ℚ) true))))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1243692917450550186859684385798698520044837080016483694791972477763077113084524484806871030008384159684657405248157011264006473909567693348522555785394522000358518918296817779087506422666138177604420780317892808281389817671949925076998867060904192 (-2692678613782144850593515063/762650500000000000000000000:ℚ) true))

private theorem localReplay450_packedTree1OK : localReplay450_packedTree1.check localReplay450_model ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 2 false true)=true := by
  decide +kernel

private def localReplay450_packedTree2 : ScopedClippedTree 54 14 :=
  .split 2 false localReplay450_packedTree0 localReplay450_packedTree1

private theorem localReplay450_packedTree2OK : localReplay450_packedTree2.check localReplay450_model (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay450_packedTree0OK,localReplay450_packedTree1OK⟩

private def localReplay450_packedTree3 : ScopedClippedTree 54 14 :=
  .split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(45561923/305060200:ℚ),(-259498277/305060200:ℚ),(45561923/305060200:ℚ),(0:ℚ),(-1/10:ℚ),(0:ℚ),(-46699/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1856322447749359172607320918859323833838686708257612732051651921736972073041781293500065144895294547152492184548010598064342366429102328965634153206501282740907009896352580277586916505979269915966401977102013716008950935829014163828581099824902405 (-2690594440520810055193449081/762650500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(45561923/305060200:ℚ),(-259498277/305060200:ℚ),(45561923/305060200:ℚ),(0:ℚ),(-1/10:ℚ),(0:ℚ),(-46699/15253010:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(948928811/7626505000:ℚ),(-6677576189/7626505000:ℚ),(948928811/7626505000:ℚ),(0:ℚ),(-1/5:ℚ),(0:ℚ),(1016801/7626505:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 1711525498509048839511561640025175154492222292656941154321660817598789437294557623527504012586585902968783172026770769777021457436626691798878282872043615004190842197067488730597388717837213430547143837594276353611303864081558889136374598100963594 (-1775607025154351755337/500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(45561923/305060200:ℚ),(-259498277/305060200:ℚ),(45561923/305060200:ℚ),(0:ℚ),(-1/10:ℚ),(0:ℚ),(-46699/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2286483221720567122443784690635556438066073496228881409062205190023142684810349681862466803852073783649227924788434010148775311069708359921504792781643362643424585615257893975242830749043016768539104050616713931463508299816598905769605925845889292 (-1349146376658924977191428579/381325250000000000000000000:ℚ) true)))

private theorem localReplay450_packedTree3OK : localReplay450_packedTree3.check localReplay450_model (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true)=true := by
  decide +kernel

private def localReplay450_packedTree4 : ScopedClippedTree 54 14 :=
  .split 0 false localReplay450_packedTree2 localReplay450_packedTree3

private theorem localReplay450_packedTree4OK : localReplay450_packedTree4.check localReplay450_model ((tailRatioRanges (1:ℚ)).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay450_packedTree2OK,localReplay450_packedTree3OK⟩

private theorem localReplay450_tree_checked : localReplay450_tree.check localReplay450_model ((tailRatioRanges (1:ℚ)).bisect 1 false false)=true := by
  rw [show localReplay450_tree=localReplay450_packedTree4 from rfl]
  exact localReplay450_packedTree4OK

private theorem localReplay450_scoped_sound_of_rows {n ns nc : ℕ} {M : ClippedChartReplay n ns nc 0}
    {p : ℝ} {a : ℚ} {X : Matrix3} (base : ClippedRowsHold M p a X) {R : RatioRanges}
    (hR : R.Contains X M.core.orders M.core.signs) (localReplay450_tree : ScopedClippedTree ns nc)
    (banks : localReplay450_tree.BanksSound M p X R) (checking : localReplay450_tree.check M R=true) : False := by
  induction localReplay450_tree generalizing R with
  | split i s l r left right =>
    have both := Bool.and_eq_true_iff.mp checking
    rcases R.covers_bisection hR i s with first | second
    · exact left first banks.1 both.1
    · exact right second banks.2 both.2
  | order i => exact ClippedChartTree.sound_of_rows base hR (.order i) checking
  | leaf rows c =>
    have localFacts : ClippedRowsHold (M.withBank rows) p a X :=
      ⟨base.chart,base.pLower,base.aLeP,base.caps,base.mainPos,banks hR,base.extra,base.support⟩
    have checked : (ClippedChartTree.leaf c).checkList (M.withBank rows) R=true := checking
    exact ClippedChartTree.sound_of_rows localFacts hR (.leaf c)
      (ClippedChartTree.check_of_checkList (.leaf c) checked)

private theorem localReplay450_numeric300Collision95ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTeGrouped4Support16 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay450_model.core.parameters p X localReplay450_model.core.orders localReplay450_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay450_model.core.signs i (localReplay450_model.core.orders i 0))
    (bank : localReplay450_tree.BanksSound localReplay450_model p X ((tailRatioRanges (1:ℚ)).bisect 1 false false))
    (ranges : ((tailRatioRanges (1:ℚ)).bisect 1 false false).Contains X localReplay450_model.core.orders localReplay450_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(3 : ℝ) by norm_num).trans_le hL
  have hCore : ClippedRowsHold localReplay450_model p (3:ℚ) X := by
    refine ⟨chart,by norm_num,(by simpa using hL),localReplay450_cap_checked,mainPos,fun j => Fin.elim0 j,?_,?_⟩
    · simp only [localReplay450_model,asRow,Row.eval]
      simp
    · intro j
      apply lpSupportRow_of_norm_support
      intro x
      have h := localReplay450_support_checked j
      have power (i : Fin 3) :
          (localReplay450_directCoeff j i).natAbs^31 * (100000000:ℕ)^21 ≤
            (localReplay450_directUpper j i)^21 * (100000000:ℕ)^31 := by
        have H := Nat.mul_le_mul_right ((100000000:ℕ)^21) (h.1 i).2
        convert H using 1
        rw [show (31:ℕ)=10+21 from rfl,pow_add]
        ac_rfl
      have bound := integer_support_interval (b := (31/10:ℝ)) (m := 31) (n := 21) (D := 100000000)
        (by norm_num) (by norm_num) pPositive (by norm_num) hU (by norm_num)
        (localReplay450_directCoeff j) (localReplay450_directUpper j) (fun i => (h.1 i).1) power h.2 x
      change (∑ i : Fin 3, (((localReplay450_directCoeff j i : ℚ)/100000000 : ℚ) : ℝ)*x i) ≤ lpNorm p x
      norm_num only [Nat.cast_ofNat] at bound
      simpa only [Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat] using bound
  exact localReplay450_scoped_sound_of_rows hCore ranges localReplay450_tree bank localReplay450_tree_checked

theorem exclude300Collision95ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTeGrouped4Support16 {p : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
    (ordered : OrderedChart p (localReplay450_model.core.parameters.k:ℝ) (localReplay450_model.core.parameters.A:ℝ)
      (localReplay450_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay450_model.core.orders localReplay450_model.core.signs)
    (floor : ∀ i : Fin 3,(63/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (pairFloor0 : ∀ i : Fin 3,
      (((45561923/305060200:ℚ) : ℚ) : ℝ) * (Finset.univ.sum fun k => lpNorm p (pairOrbitRow P k)) -
      (((46699/15253010:ℚ) : ℚ) : ℝ) * lpNorm p (total (pairOrbitRow P)) -
      (((1/10:ℚ) : ℚ) : ℝ) * lpNorm p (pair (pairOrbitRow P) i) ≤ lpNorm p (pairOrbitRow P i))
    (pairFloor1 : ∀ i : Fin 3,
      (((948928811/7626505000:ℚ) : ℚ) : ℝ) * (Finset.univ.sum fun k => lpNorm p (pairOrbitRow P k)) -
      (((-1016801/7626505:ℚ) : ℚ) : ℝ) * lpNorm p (total (pairOrbitRow P)) -
      (((1/5:ℚ) : ℚ) : ℝ) * lpNorm p (pair (pairOrbitRow P) i) ≤ lpNorm p (pairOrbitRow P i))
    (pairFloor2 : ∀ i : Fin 3,
      (((759309547/7626505000:ℚ) : ℚ) : ℝ) * (Finset.univ.sum fun k => lpNorm p (pairOrbitRow P k)) -
      (((-4110903/15253010:ℚ) : ℚ) : ℝ) * lpNorm p (total (pairOrbitRow P)) -
      (((3/10:ℚ) : ℚ) : ℝ) * lpNorm p (pair (pairOrbitRow P) i) ≤ lpNorm p (pairOrbitRow P i))
    (region : ((tailRatioRanges (1:ℚ)).bisect 1 false false).Contains (pairOrbitRow P) localReplay450_model.core.orders localReplay450_model.core.signs) : False := by
  have hA : (localReplay450_model.core.parameters.A:ℝ)<3 := by
    change (((2525301/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<localReplay450_model.core.parameters.k := by
    change (1:ℝ)<(((27331/25000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<localReplay450_model.core.parameters.d := by
    change (0:ℝ)<(((693361/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay450_model.core.parameters.firstTail:ℝ)=(251984209979/200000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)=(251984209979/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay450_model.core.parameters.firstTail:ℝ)+(localReplay450_model.core.parameters.secondTail:ℝ)=(576899828123/400000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)+(((14586281633/80000000000:ℚ):ℚ):ℝ)=(576899828123/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (3 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(251984209979/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(3:ℚ)) ⟨251984209979, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(576899828123/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(3:ℚ)) ⟨576899828123, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay450_model.core.signs i (localReplay450_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply localReplay450_numeric300Collision95ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTeGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
  · constructor
    · constructor
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(948928811/7626505000:ℚ),(-6677576189/7626505000:ℚ),(948928811/7626505000:ℚ),(0:ℚ),(-1/5:ℚ),(0:ℚ),(1016801/7626505:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(948928811/7626505000:ℚ),(-6677576189/7626505000:ℚ),(948928811/7626505000:ℚ),(0:ℚ),(-1/5:ℚ),(0:ℚ),(1016801/7626505:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (948928811/7626505000:ℚ) (-1016801/7626505:ℚ) (1/5:ℚ) 1 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact stationaryPairDeficitRule.sound (948928811/7626505000:ℚ) (-1016801/7626505:ℚ) (1/5:ℚ) 1 (pairFloor1 1)
          · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
    · constructor
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
  · constructor
    · intro region
      intro j
      let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
      change rowOk _
      fin_cases j
      · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(45561923/305060200:ℚ),(-259498277/305060200:ℚ),(45561923/305060200:ℚ),(0:ℚ),(-1/10:ℚ),(0:ℚ),(-46699/15253010:ℚ)]) (0:ℚ))
        have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(45561923/305060200:ℚ),(-259498277/305060200:ℚ),(45561923/305060200:ℚ),(0:ℚ),(-1/10:ℚ),(0:ℚ),(-46699/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (45561923/305060200:ℚ) (46699/15253010:ℚ) (1/10:ℚ) 1 := by
          congr 1
          funext i
          fin_cases i <;> decide +kernel
        rw [h]
        exact stationaryPairDeficitRule.sound (45561923/305060200:ℚ) (46699/15253010:ℚ) (1/10:ℚ) 1 (pairFloor0 1)
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(45561923/305060200:ℚ),(-259498277/305060200:ℚ),(45561923/305060200:ℚ),(0:ℚ),(-1/10:ℚ),(0:ℚ),(-46699/15253010:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(45561923/305060200:ℚ),(-259498277/305060200:ℚ),(45561923/305060200:ℚ),(0:ℚ),(-1/10:ℚ),(0:ℚ),(-46699/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (45561923/305060200:ℚ) (46699/15253010:ℚ) (1/10:ℚ) 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact stationaryPairDeficitRule.sound (45561923/305060200:ℚ) (46699/15253010:ℚ) (1/10:ℚ) 1 (pairFloor0 1)
        · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(948928811/7626505000:ℚ),(-6677576189/7626505000:ℚ),(948928811/7626505000:ℚ),(0:ℚ),(-1/5:ℚ),(0:ℚ),(1016801/7626505:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(948928811/7626505000:ℚ),(-6677576189/7626505000:ℚ),(948928811/7626505000:ℚ),(0:ℚ),(-1/5:ℚ),(0:ℚ),(1016801/7626505:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (948928811/7626505000:ℚ) (-1016801/7626505:ℚ) (1/5:ℚ) 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact stationaryPairDeficitRule.sound (948928811/7626505000:ℚ) (-1016801/7626505:ℚ) (1/5:ℚ) 1 (pairFloor1 1)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(45561923/305060200:ℚ),(-259498277/305060200:ℚ),(45561923/305060200:ℚ),(0:ℚ),(-1/10:ℚ),(0:ℚ),(-46699/15253010:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(45561923/305060200:ℚ),(-259498277/305060200:ℚ),(45561923/305060200:ℚ),(0:ℚ),(-1/10:ℚ),(0:ℚ),(-46699/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (45561923/305060200:ℚ) (46699/15253010:ℚ) (1/10:ℚ) 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact stationaryPairDeficitRule.sound (45561923/305060200:ℚ) (46699/15253010:ℚ) (1/10:ℚ) 1 (pairFloor0 1)

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay451_supportWords : Array ℕ := #[456477056044575532845669247551874296585753537497809152534942039105236480793870234389363316341579102204052522578890771069642081516439172840756946766779938891806591906312526895767950075308499850381912916463788212116972063788008278456429242079985923646887956420243684741752032271343864726704163808838192269119201101834964199973776017125562714852348631492572409689138192209745672069029296385173758743939745207241841086,
  682729404004917127199203033973378984546296273941843924645073960739578494148353646684450627026102090526163483895967230824283879741463557912096294148500884426505850707554000166190190067950527454428728472983435535494332201050699680088680585836588670633542785588336160263455899960961981187328899098055896827580677367258821745276400376660709400440047795452282671748853215306350704548939774411003078333263848151605651181,
  778154892413638424844501175937208941666975365553667704116668761895402503204614643202285208539515423077285877835674688414293135362048508866019274369997880431070307134559583225449925060841850833462156475715849194465462156387339441092682674654856148198327660613107113496445456109738938233672670485195340560553359235290830862086693238100829453625409522376887238521407608925285068357335343556679962583905190561072143531,
  1219175718877243017722644386422065075336104939400159679086027006377492353790215822529653011220832202069106931343602847015502633506169108005591271723248178157546448079273844655098307732375975121762147778601512064597301125909076043678674698996911223007461937197347083056289805017977967115125364931753707667034862750893313527957505420471306107868822900230511272469282303451270016000219822928705067218562597568446860459,
  656733483423584325460034194265115878787410273422122793215311767455411007793584268476967719782810754430616069533413322385786762561515840194991711743237490519586040435859065362611395523685207232980214898552827630599237576553952179187646445055111637367372044353420926255695427191491789029675766125318087267306608189230019284350998293666084799312150691453124573495041062892712657890081748387228566291934987787228930675,
  358048056983520450502965674106809132929170121349054043918484802860288780080811198775939088038129302117754808155340065642099977142922676000634687359970712430450178531107300436243224579428077100262814335073513920802242815310420457395591938767666512620354854215899944387068407515258791226425928540472677678482654206196682072802004361320728235493562383257774470099368065884670297374716703719663118964044649626051300209,
  391063591149049384585001964137474310578611186282645321447179390802992779795256753728411674683422780560783596811441456291124500265638819409924823369006836578575747493322355856196560294609047832481597703905930679985703176974594999056490717279115502383019568617525973086850372590438672911497939941284381587539047863310145696682081643749086292570820048000411930836920892558711096101524472933759333201298319560450502547,
  120522640401333046548550093199796948841403934803130100616074446463418427112190311344189832849620231729602081867026393257120523322336489231212822409087541738953293422241534063389758601257234830285489524547083797949031484178217550372243705706062685402762701084561956774258155766481492654]

private def localReplay451_model : ClippedChartReplay 64 123 24 0 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![0,1,2],![1,2,0]],![![true,true,true],![true,false,false],![true,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (31/21:ℚ) localReplay451_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7792179692861/10000000000000:ℚ),(1630149639/3125000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8711550119403/10000000000000:ℚ),(844434497929/2500000000000:ℚ),(1017316715621/7500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7121851197247/10000000000000:ℚ),(1639283959007/2500000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2050406932893/2500000000000:ℚ),(2198791383689/5000000000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2599210498949/10000000000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(718178295591/1000000000000:ℚ),(1058091317/1953125000:ℚ),(40038613721/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3717114388807/5000000000000:ℚ),(645622715167/1250000000000:ℚ),(128598727171/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(5781194206019/10000000000000:ℚ),(1463317568411/2500000000000:ℚ),(697007805853/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6125338482173/10000000000000:ℚ),(645622715167/1250000000000:ℚ),(1566087749783/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8711550119403/10000000000000:ℚ),(844434497929/2500000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8865886394799/10000000000000:ℚ),(792989072797/2500000000000:ℚ),(40038613721/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(526921343293/625000000000:ℚ),(2084234503131/5000000000000:ℚ),(128598727171/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7121851197247/10000000000000:ℚ),(2084234503131/5000000000000:ℚ),(1566087749783/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5781194206019/10000000000000:ℚ),(5463659407171/7500000000000:ℚ),(1017316715621/7500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(718178295591/1000000000000:ℚ),(1058091317/1953125000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(942791009861/1250000000000:ℚ),(2084234503131/5000000000000:ℚ),(572805434071/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5781194206019/10000000000000:ℚ),(145880382319/312500000000:ℚ),(15520036183/39062500000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7792179692861/10000000000000:ℚ),(792989072797/2500000000000:ℚ),(697007805853/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7792179692861/10000000000000:ℚ),(145880382319/312500000000:ℚ),(161476910049/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7792179692861/10000000000000:ℚ),(792989072797/2500000000000:ℚ),(697007805853/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3521312425471/5000000000000:ℚ),(145880382319/312500000000:ℚ),(572805434071/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(25189642481/40000000000:ℚ),(645622715167/1250000000000:ℚ),(697007805853/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5781194206019/10000000000000:ℚ),(145880382319/312500000000:ℚ),(15520036183/39062500000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def localReplay451_tree : ScopedClippedTree 123 24 :=
  .split 2 false
  (.split 1 false
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2172450094755878714277468821740538734052776695030032974365153701150183004175636067625073209615537225118244029259853205682820056874725901379234883147295725061853135645029188769126988498103563566511053483364005515378925754668340181450015673025601666 (-539643039745895279809978527/152530100000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(45561923/305060200:ℚ),(-259498277/305060200:ℚ),(45561923/305060200:ℚ),(0:ℚ),(-1/10:ℚ),(0:ℚ),(-46699/15253010:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(948928811/7626505000:ℚ),(-6677576189/7626505000:ℚ),(948928811/7626505000:ℚ),(0:ℚ),(-1/5:ℚ),(0:ℚ),(1016801/7626505:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 2533359553661128746207538621436500252215318614119509800507693557639834024885333118625377023815119257793805331342707524272830727532504207198272949325003774082759040942494757118912757156016207336121617866714361578886443835216547926187066114949574915 (-530036277804929238110338501/152530100000000000000000000:ℚ) true)))
  (.split 1 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2780333561594359445728877816684265082389238474172144554070652724539002612839872296505810249747876791176418147430632388004441610481973754260623079481862598528172578407791655149886668829917537729422158562180003903212840151870452937739912094957912325 (-167869950511786027638903939/47665656250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(948928811/7626505000:ℚ),(-6677576189/7626505000:ℚ),(948928811/7626505000:ℚ),(0:ℚ),(-1/5:ℚ),(0:ℚ),(1016801/7626505:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 2477619901919215305278374557224602371136328077405661903653744311800841298732058143281121057152927570915368203788867499330733061138391765682439152743129245286770249646511754077555934208890769851561561832845701052728339159830050384142778449338630274 (-2711023806220257940031747817/762650500000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.split 2 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1465450083661443750645796625837716970939204383317560276243676665813241034194866517886493710348414324723623982262362071193665593904425888363655674026969009264472730076096355223310662519002797201867740659941534606014430004989788294309359857064345856 (-2672728352438778882241109403/762650500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1866209628478230983594248303984636884248462669185323243047945418066865386109747144065070996475825488059020741699705017466217632694827590660557403398837586289501808456824381808849344520142322500161346686285608269084485219450984315351156624257319168 (-135723658017350530159242543/38132525000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2451158902472654959402629365424120042269547842326307191445739308884545854563067117415148950818420020942054483487558597687754538363400216500184563232400200365431673560748348806168141014678480057625655506705578357794981362253177627642661947692679424 (-672181971107209561998470397/190662625000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2810095254232126189505782267853978982693934657595922380081917275938327060957620321942383064888393805745719800883034798191572143345072558284886688224936939957022981098719558741997570997892207412029375469855248374190518075485311132092356300993593600 (-270249314409335937420369713/76265050000000000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(948928811/7626505000:ℚ),(-6677576189/7626505000:ℚ),(948928811/7626505000:ℚ),(0:ℚ),(-1/5:ℚ),(0:ℚ),(1016801/7626505:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 3025665258410316382194601009392461191272575541341130952704164781024182291354660800774086433937311679618724270796100419701405375481174466969230469835219267371359830304562614679890971790042505161376713716329518519361757007513087608051776452777869572 (-8305411722800857323446499/2383282812500000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(948928811/7626505000:ℚ),(-6677576189/7626505000:ℚ),(948928811/7626505000:ℚ),(0:ℚ),(-1/5:ℚ),(0:ℚ),(1016801/7626505:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 3072895768374865566351040415064857541178469692174730719598749296871830145691889726548567838514055849494731325806762547696309304973743669395096112606423343083125930621580435439170945825568812771820841105940316756831954334051978145560999268749238531 (-1349609396269120076581695987/381325250000000000000000000:ℚ) true))))
  (.split 2 false
  (.split 1 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2541463353092382364035302183485487104040444711154307802238505870705528388759641875898070139068393670715192457818710985513378481624133995920809472834813924931610374318400357307228749397706422633711217414979040166478542563263192311529211090441208064 (-2709238415734310795839459701/762650500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2707011449764059493829085180544312736430704062791378383380106901635351058633745618102153610520298565880489937169952670171874223833071207699141902933537015176694922180138633858854176459468541336154583440080055013252180672933974076421735341217951874 (-875968093190528474649/250000000000000000000:ℚ) true)))
  (.split 2 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2457453403909568109349043336760893118490191222741380580138350643333734323437135652491593339953271245324649770551278051552835913429772933392742938961279566268441051169201310940718068185731527135754573154992083379208346331149304057283185130209857797 (-2693757784931455094480800821/762650500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1875631142167919570804344604146985822070943400396857124772410478936149215307053163759345080863386533017068991461026317264102996638792810751037179842642695519557060918364610913151960933240408156923821234072568549088432500006450410372806880389456002 (-84794480358560423143968567/23832828125000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 false
  (.split 2 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2377888181237964969741291861031388454171087919205527460588489251466195803002051969759075522825000497003218448294241031312030319871672084734736160166548880805275173212834372189915038718835685916460664069289170042795039714599143251566501905350656256 (-267461490871341327268498851/76265050000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2443911838708301294671972318634069190935386156415009066485896530162789004068355829889118578190825422837997146848106279892436233408736778905584496935061076011979090704175018834423142767430208749024829487507208125033053778034977798698760513631682816 (-222422101886287959843/62500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3008552085884575230585342658708513047527574848759129613810725443338150366612287261971571903870731714949947880767682242558430295840796958816355237828443711909643156183361652761376165597099477639713935952114412447321107712713240641515697839956427008 (-1356929276837522181905605329/381325250000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3083346604698766980557613915630249161447510707875236634830790053210538020669515306638946501687808864993719140026332694004874235550728939631266628402547800373024985524031166089847280841843401726519533741209450452787940447103224702826959508413878529 (-1354199385221644008146583807/381325250000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2993631882652379361401582064628680424624669523225061942288834658116515667363278998267932989107564327759852251821356888427296658105130893398933098876032590471473848876608830903316674870817730503252389354866488296190773001302273870819158855984984334 (-44335715862824158943/12500000000000000000:ℚ) true))))
  (.split 2 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1701769255704216656992534940678810538383001140868977370093203865897325449755988073041321456961210152477334954086013865682691269449037544729354415543427563294512233350957499636693197722823334348838547233655226590506795694495611932442054512785387781 (-541566369849573080804090457/152530100000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1583814268328807811315795691306834954316310705816277745150354723302011468434389819685718785627192651980882797698344941851531184122777487955166945037589078473152975899944089919687615999150303336853800099637514945084676163536960298802990755784503557 (-2713659080867010242067729909/762650500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 851407950133188448411143029954137733060250695897881541748968333386833286808585803442477126500054238374723674950941506473526652432464872449764979749237895141410837810826688623215182017384019979857472079270657152230996692277501680558031391368077568 (-2713273509216827215682049573/762650500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 879487479848673134799407632724384224674658992766531863730999486310391312831073640806276285955828954780718172246647110693181413920685704534235652504414474014041462872694273976902830114451009623618594913268614747317617197353003256536474786825163010 (-1355438723896371741643782403/381325250000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 727645356609123212787702480681767702281652964095542229314109132619014971369789751464887606321762394630983376575105667135588902242996553279581372975863967054592973037243641447596670530550111395019799418975200407330129022981684621128881799880253570 (-1778583258638550951963/500000000000000000000:ℚ) true)))))))))

private theorem localReplay451_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay451_model.capPower j) (localReplay451_model.caps j) (3:ℚ) := by
  decide +kernel

private def localReplay451_directCaps : Array ℕ := #[15266392531064459799687, 55474912057039803530610, 230049284445148230341750, 213688842072051221614550, 15874044576189879596735, 28388587820861466417332, 211323289595114014368276, 8171188640238001587616, 64772590682773401977031, 35489807363060996070567, 324304569859324679369949, 34513790701053395471951, 163510852706787910089438, 292820743985192638276070, 98616047918290860108271, 242429697830733948934532, 553050145099329114708600, 53666183281576716755, 22578132940397665262122, 76562744802819094420386, 902917141660517797531053, 17496790802195183729385, 686852211939810154811097, 27942115591848168084061, 80498620573675050743915, 80444397301666315769734, 383547484989115496432259, 46841867731858153196286, 408038654487409364002396, 340430203610326140986278, 82932994548038827159137, 70439540792355410343915, 164475786673912258352256, 145894996536941906664474, 694568463179480191042749, 735347945315783055702460, 466477003284960438480684, 467643921474850320125620, 156579226929838481126344, 940783209171722027183480, 82890462529927267572660, 156175705719808436821425, 1476210494370368845712527, 100258651170733781360377, 325062210983520302860016, 140556644144709870370686, 148368912610365534983821, 255874374486744307580938, 190392378837531696842353, 1021004391269262041662644, 1194536839570464445125568, 252988863863479953009236, 275901197298719383858852, 19442887715791925520, 176144990458590399492044, 203331762514035200299283, 439201906832019191288569, 91104003537580972228221, 5654863933487286763170, 402129440142959018026266, 235053460979384784290653, 181895015565283128, 448949966608750508417308, 1760145121004232600772632, 250826382281585875922047, 578650411236754775600228, 546513336375412274348258, 335182298737889593668111, 165163881502453373870920, 16989183869095724631, 13116064254509842375, 557534274164883251947551, 2093796845635030082745, 545348795378878753671277, 325143380396939600188, 354236722534897530697581, 18189570531500052790051, 277120593344948048640303, 375236732809534635634449, 34755269166512729144389, 237101387928762526991571, 583685451107609912209492, 566059551312451491828737, 309700224551182190552948, 49887814272260904462937, 290339069610708527013844, 320075833707980943090891, 305625281125222685612282, 564455297211219304815528, 72167373845043426206281, 527818317103980052984794, 469074692928501130610448, 342395478065212498932104, 341234540097957538805515, 495370278227311738312693, 495679747594785057100378, 356731768410542218037212, 480911885713341822864027, 480963046851829924950779, 238698889093965686960106, 280083858112132672061459, 180666314690423480442932, 809864276596688825215565, 116733555668222704030912, 460905829877498658242318, 11286418241156082911027, 62339853876014946837004, 449939438831681167540409, 657400892210717680352168, 442901897050611026633522, 596668788248057460645585, 404391743491068180110712, 108700791732906550876924, 602856211565739250909000, 106865106884683594652600, 585075189621899132719082, 123866735892864638543534, 463581183866873911452776, 66786961307119713600509, 82931519609388722277146, 464715892687980090200864, 528086532098816448979460, 565332093506582005004340]

private def localReplay451_directCoeff (j : Fin 123) (i : Fin 3) : ℤ :=
  let code := localReplay451_supportWords[j.val/16]! >>> (86*(j.val%16))
  (((code >>> (2+28*i.val)) % (2^28)):ℤ)-100000000

private def localReplay451_directUpper (j : Fin 123) (i : Fin 3) : ℕ :=
  (localReplay451_directCaps[j.val]! >>> (27*i.val)) % (2^27)

private abbrev localReplay451_directValid (j : Fin 123) : Prop :=
  (∀ i : Fin 3, (localReplay451_directCoeff j i).natAbs≤100000000 ∧
    (localReplay451_directCoeff j i).natAbs^31≤(100000000:ℕ)^10*(localReplay451_directUpper j i)^21) ∧
  localReplay451_directUpper j 0 + localReplay451_directUpper j 1 + localReplay451_directUpper j 2≤100000000

private def localReplay451_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤123) (j : Fin n) :
    Fin 123 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay451_supportThrough32 : ∀ j : Fin 32,localReplay451_directValid (localReplay451_supportIndex 0 (by decide) j) := by
  decide +kernel

private theorem localReplay451_supportThrough64 : ∀ j : Fin 32,localReplay451_directValid (localReplay451_supportIndex 32 (by decide) j) := by
  decide +kernel

private theorem localReplay451_supportThrough96 : ∀ j : Fin 32,localReplay451_directValid (localReplay451_supportIndex 64 (by decide) j) := by
  decide +kernel

private theorem localReplay451_supportThrough123 : ∀ j : Fin 27,localReplay451_directValid (localReplay451_supportIndex 96 (by decide) j) := by
  decide +kernel

private theorem localReplay451_support_checked : ∀ j,localReplay451_directValid j := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay451_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay451_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h64 : j.val<64
  · let offset : Fin 32 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay451_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay451_supportThrough64 offset
    rwa [atIndex] at valid
  by_cases h96 : j.val<96
  · let offset : Fin 32 := ⟨j.val-64,by omega⟩
    have atIndex : localReplay451_supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := localReplay451_supportThrough96 offset
    rwa [atIndex] at valid
  by_cases h123 : j.val<123
  · let offset : Fin 27 := ⟨j.val-96,by omega⟩
    have atIndex : localReplay451_supportIndex 96 (by decide) offset=j := by
      apply Fin.ext
      change 96+(j.val-96)=j.val
      omega
    have valid := localReplay451_supportThrough123 offset
    rwa [atIndex] at valid
  omega

private def localReplay451_packedTree0 : ScopedClippedTree 123 24 :=
  .split 1 false
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2172450094755878714277468821740538734052776695030032974365153701150183004175636067625073209615537225118244029259853205682820056874725901379234883147295725061853135645029188769126988498103563566511053483364005515378925754668340181450015673025601666 (-539643039745895279809978527/152530100000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(45561923/305060200:ℚ),(-259498277/305060200:ℚ),(45561923/305060200:ℚ),(0:ℚ),(-1/10:ℚ),(0:ℚ),(-46699/15253010:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(948928811/7626505000:ℚ),(-6677576189/7626505000:ℚ),(948928811/7626505000:ℚ),(0:ℚ),(-1/5:ℚ),(0:ℚ),(1016801/7626505:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 2533359553661128746207538621436500252215318614119509800507693557639834024885333118625377023815119257793805331342707524272830727532504207198272949325003774082759040942494757118912757156016207336121617866714361578886443835216547926187066114949574915 (-530036277804929238110338501/152530100000000000000000000:ℚ) true)))
  (.split 1 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2780333561594359445728877816684265082389238474172144554070652724539002612839872296505810249747876791176418147430632388004441610481973754260623079481862598528172578407791655149886668829917537729422158562180003903212840151870452937739912094957912325 (-167869950511786027638903939/47665656250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(948928811/7626505000:ℚ),(-6677576189/7626505000:ℚ),(948928811/7626505000:ℚ),(0:ℚ),(-1/5:ℚ),(0:ℚ),(1016801/7626505:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 2477619901919215305278374557224602371136328077405661903653744311800841298732058143281121057152927570915368203788867499330733061138391765682439152743129245286770249646511754077555934208890769851561561832845701052728339159830050384142778449338630274 (-2711023806220257940031747817/762650500000000000000000000:ℚ) true)))

private theorem localReplay451_packedTree0OK : localReplay451_packedTree0.check localReplay451_model (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def localReplay451_packedTree1 : ScopedClippedTree 123 24 :=
  .split 1 false
  (.split 2 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1465450083661443750645796625837716970939204383317560276243676665813241034194866517886493710348414324723623982262362071193665593904425888363655674026969009264472730076096355223310662519002797201867740659941534606014430004989788294309359857064345856 (-2672728352438778882241109403/762650500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1866209628478230983594248303984636884248462669185323243047945418066865386109747144065070996475825488059020741699705017466217632694827590660557403398837586289501808456824381808849344520142322500161346686285608269084485219450984315351156624257319168 (-135723658017350530159242543/38132525000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2451158902472654959402629365424120042269547842326307191445739308884545854563067117415148950818420020942054483487558597687754538363400216500184563232400200365431673560748348806168141014678480057625655506705578357794981362253177627642661947692679424 (-672181971107209561998470397/190662625000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2810095254232126189505782267853978982693934657595922380081917275938327060957620321942383064888393805745719800883034798191572143345072558284886688224936939957022981098719558741997570997892207412029375469855248374190518075485311132092356300993593600 (-270249314409335937420369713/76265050000000000000000000:ℚ) true)))

private theorem localReplay451_packedTree1OK : localReplay451_packedTree1.check localReplay451_model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def localReplay451_packedTree2 : ScopedClippedTree 123 24 :=
  .split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(948928811/7626505000:ℚ),(-6677576189/7626505000:ℚ),(948928811/7626505000:ℚ),(0:ℚ),(-1/5:ℚ),(0:ℚ),(1016801/7626505:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 3025665258410316382194601009392461191272575541341130952704164781024182291354660800774086433937311679618724270796100419701405375481174466969230469835219267371359830304562614679890971790042505161376713716329518519361757007513087608051776452777869572 (-8305411722800857323446499/2383282812500000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(948928811/7626505000:ℚ),(-6677576189/7626505000:ℚ),(948928811/7626505000:ℚ),(0:ℚ),(-1/5:ℚ),(0:ℚ),(1016801/7626505:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 3072895768374865566351040415064857541178469692174730719598749296871830145691889726548567838514055849494731325806762547696309304973743669395096112606423343083125930621580435439170945825568812771820841105940316756831954334051978145560999268749238531 (-1349609396269120076581695987/381325250000000000000000000:ℚ) true))

private theorem localReplay451_packedTree2OK : localReplay451_packedTree2.check localReplay451_model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def localReplay451_packedTree3 : ScopedClippedTree 123 24 :=
  .split 0 false localReplay451_packedTree1 localReplay451_packedTree2

private theorem localReplay451_packedTree3OK : localReplay451_packedTree3.check localReplay451_model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay451_packedTree1OK,localReplay451_packedTree2OK⟩

private def localReplay451_packedTree4 : ScopedClippedTree 123 24 :=
  .split 1 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2541463353092382364035302183485487104040444711154307802238505870705528388759641875898070139068393670715192457818710985513378481624133995920809472834813924931610374318400357307228749397706422633711217414979040166478542563263192311529211090441208064 (-2709238415734310795839459701/762650500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2707011449764059493829085180544312736430704062791378383380106901635351058633745618102153610520298565880489937169952670171874223833071207699141902933537015176694922180138633858854176459468541336154583440080055013252180672933974076421735341217951874 (-875968093190528474649/250000000000000000000:ℚ) true)))
  (.split 2 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2457453403909568109349043336760893118490191222741380580138350643333734323437135652491593339953271245324649770551278051552835913429772933392742938961279566268441051169201310940718068185731527135754573154992083379208346331149304057283185130209857797 (-2693757784931455094480800821/762650500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1875631142167919570804344604146985822070943400396857124772410478936149215307053163759345080863386533017068991461026317264102996638792810751037179842642695519557060918364610913151960933240408156923821234072568549088432500006450410372806880389456002 (-84794480358560423143968567/23832828125000000000000000:ℚ) true)))

private theorem localReplay451_packedTree4OK : localReplay451_packedTree4.check localReplay451_model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 false false)=true := by
  decide +kernel

private def localReplay451_packedTree5 : ScopedClippedTree 123 24 :=
  .split 2 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2377888181237964969741291861031388454171087919205527460588489251466195803002051969759075522825000497003218448294241031312030319871672084734736160166548880805275173212834372189915038718835685916460664069289170042795039714599143251566501905350656256 (-267461490871341327268498851/76265050000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2443911838708301294671972318634069190935386156415009066485896530162789004068355829889118578190825422837997146848106279892436233408736778905584496935061076011979090704175018834423142767430208749024829487507208125033053778034977798698760513631682816 (-222422101886287959843/62500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3008552085884575230585342658708513047527574848759129613810725443338150366612287261971571903870731714949947880767682242558430295840796958816355237828443711909643156183361652761376165597099477639713935952114412447321107712713240641515697839956427008 (-1356929276837522181905605329/381325250000000000000000000:ℚ) true)))

private theorem localReplay451_packedTree5OK : localReplay451_packedTree5.check localReplay451_model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 false true).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def localReplay451_packedTree6 : ScopedClippedTree 123 24 :=
  .split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3083346604698766980557613915630249161447510707875236634830790053210538020669515306638946501687808864993719140026332694004874235550728939631266628402547800373024985524031166089847280841843401726519533741209450452787940447103224702826959508413878529 (-1354199385221644008146583807/381325250000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2993631882652379361401582064628680424624669523225061942288834658116515667363278998267932989107564327759852251821356888427296658105130893398933098876032590471473848876608830903316674870817730503252389354866488296190773001302273870819158855984984334 (-44335715862824158943/12500000000000000000:ℚ) true))

private theorem localReplay451_packedTree6OK : localReplay451_packedTree6.check localReplay451_model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 false true).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def localReplay451_packedTree7 : ScopedClippedTree 123 24 :=
  .split 0 false localReplay451_packedTree5 localReplay451_packedTree6

private theorem localReplay451_packedTree7OK : localReplay451_packedTree7.check localReplay451_model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay451_packedTree5OK,localReplay451_packedTree6OK⟩

private def localReplay451_packedTree8 : ScopedClippedTree 123 24 :=
  .leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1701769255704216656992534940678810538383001140868977370093203865897325449755988073041321456961210152477334954086013865682691269449037544729354415543427563294512233350957499636693197722823334348838547233655226590506795694495611932442054512785387781 (-541566369849573080804090457/152530100000000000000000000:ℚ) true)

private theorem localReplay451_packedTree8OK : localReplay451_packedTree8.check localReplay451_model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 false true).bisect 1 true true).bisect 2 true false)=true := by
  decide +kernel

private def localReplay451_packedTree9 : ScopedClippedTree 123 24 :=
  .split 2 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1583814268328807811315795691306834954316310705816277745150354723302011468434389819685718785627192651980882797698344941851531184122777487955166945037589078473152975899944089919687615999150303336853800099637514945084676163536960298802990755784503557 (-2713659080867010242067729909/762650500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 851407950133188448411143029954137733060250695897881541748968333386833286808585803442477126500054238374723674950941506473526652432464872449764979749237895141410837810826688623215182017384019979857472079270657152230996692277501680558031391368077568 (-2713273509216827215682049573/762650500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 879487479848673134799407632724384224674658992766531863730999486310391312831073640806276285955828954780718172246647110693181413920685704534235652504414474014041462872694273976902830114451009623618594913268614747317617197353003256536474786825163010 (-1355438723896371741643782403/381325250000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 727645356609123212787702480681767702281652964095542229314109132619014971369789751464887606321762394630983376575105667135588902242996553279581372975863967054592973037243641447596670530550111395019799418975200407330129022981684621128881799880253570 (-1778583258638550951963/500000000000000000000:ℚ) true))))

private theorem localReplay451_packedTree9OK : localReplay451_packedTree9.check localReplay451_model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 false true).bisect 1 true true).bisect 2 true true)=true := by
  decide +kernel

private def localReplay451_packedTree10 : ScopedClippedTree 123 24 :=
  .split 2 true localReplay451_packedTree8 localReplay451_packedTree9

private theorem localReplay451_packedTree10OK : localReplay451_packedTree10.check localReplay451_model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay451_packedTree8OK,localReplay451_packedTree9OK⟩

private def localReplay451_packedTree11 : ScopedClippedTree 123 24 :=
  .split 1 true localReplay451_packedTree7 localReplay451_packedTree10

private theorem localReplay451_packedTree11OK : localReplay451_packedTree11.check localReplay451_model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay451_packedTree7OK,localReplay451_packedTree10OK⟩

private def localReplay451_packedTree12 : ScopedClippedTree 123 24 :=
  .split 2 false localReplay451_packedTree4 localReplay451_packedTree11

private theorem localReplay451_packedTree12OK : localReplay451_packedTree12.check localReplay451_model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay451_packedTree4OK,localReplay451_packedTree11OK⟩

private def localReplay451_packedTree13 : ScopedClippedTree 123 24 :=
  .split 1 true localReplay451_packedTree3 localReplay451_packedTree12

private theorem localReplay451_packedTree13OK : localReplay451_packedTree13.check localReplay451_model (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay451_packedTree3OK,localReplay451_packedTree12OK⟩

private def localReplay451_packedTree14 : ScopedClippedTree 123 24 :=
  .split 2 false localReplay451_packedTree0 localReplay451_packedTree13

private theorem localReplay451_packedTree14OK : localReplay451_packedTree14.check localReplay451_model ((tailRatioRanges (1:ℚ)).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay451_packedTree0OK,localReplay451_packedTree13OK⟩

private theorem localReplay451_tree_checked : localReplay451_tree.check localReplay451_model ((tailRatioRanges (1:ℚ)).bisect 1 false true)=true := by
  rw [show localReplay451_tree=localReplay451_packedTree14 from rfl]
  exact localReplay451_packedTree14OK

private theorem localReplay451_scoped_sound_of_rows {n ns nc : ℕ} {M : ClippedChartReplay n ns nc 0}
    {p : ℝ} {a : ℚ} {X : Matrix3} (base : ClippedRowsHold M p a X) {R : RatioRanges}
    (hR : R.Contains X M.core.orders M.core.signs) (localReplay451_tree : ScopedClippedTree ns nc)
    (banks : localReplay451_tree.BanksSound M p X R) (checking : localReplay451_tree.check M R=true) : False := by
  induction localReplay451_tree generalizing R with
  | split i s l r left right =>
    have both := Bool.and_eq_true_iff.mp checking
    rcases R.covers_bisection hR i s with first | second
    · exact left first banks.1 both.1
    · exact right second banks.2 both.2
  | order i => exact ClippedChartTree.sound_of_rows base hR (.order i) checking
  | leaf rows c =>
    have localFacts : ClippedRowsHold (M.withBank rows) p a X :=
      ⟨base.chart,base.pLower,base.aLeP,base.caps,base.mainPos,banks hR,base.extra,base.support⟩
    have checked : (ClippedChartTree.leaf c).checkList (M.withBank rows) R=true := checking
    exact ClippedChartTree.sound_of_rows localFacts hR (.leaf c)
      (ClippedChartTree.check_of_checkList (.leaf c) checked)

private theorem localReplay451_numeric300Collision95ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTfGrouped4Support16 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay451_model.core.parameters p X localReplay451_model.core.orders localReplay451_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay451_model.core.signs i (localReplay451_model.core.orders i 0))
    (bank : localReplay451_tree.BanksSound localReplay451_model p X ((tailRatioRanges (1:ℚ)).bisect 1 false true))
    (ranges : ((tailRatioRanges (1:ℚ)).bisect 1 false true).Contains X localReplay451_model.core.orders localReplay451_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(3 : ℝ) by norm_num).trans_le hL
  have hCore : ClippedRowsHold localReplay451_model p (3:ℚ) X := by
    refine ⟨chart,by norm_num,(by simpa using hL),localReplay451_cap_checked,mainPos,fun j => Fin.elim0 j,?_,?_⟩
    · simp only [localReplay451_model,asRow,Row.eval]
      simp
    · intro j
      apply lpSupportRow_of_norm_support
      intro x
      have h := localReplay451_support_checked j
      have power (i : Fin 3) :
          (localReplay451_directCoeff j i).natAbs^31 * (100000000:ℕ)^21 ≤
            (localReplay451_directUpper j i)^21 * (100000000:ℕ)^31 := by
        have H := Nat.mul_le_mul_right ((100000000:ℕ)^21) (h.1 i).2
        convert H using 1
        rw [show (31:ℕ)=10+21 from rfl,pow_add]
        ac_rfl
      have bound := integer_support_interval (b := (31/10:ℝ)) (m := 31) (n := 21) (D := 100000000)
        (by norm_num) (by norm_num) pPositive (by norm_num) hU (by norm_num)
        (localReplay451_directCoeff j) (localReplay451_directUpper j) (fun i => (h.1 i).1) power h.2 x
      change (∑ i : Fin 3, (((localReplay451_directCoeff j i : ℚ)/100000000 : ℚ) : ℝ)*x i) ≤ lpNorm p x
      norm_num only [Nat.cast_ofNat] at bound
      simpa only [Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat] using bound
  exact localReplay451_scoped_sound_of_rows hCore ranges localReplay451_tree bank localReplay451_tree_checked

theorem exclude300Collision95ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTfGrouped4Support16 {p : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
    (ordered : OrderedChart p (localReplay451_model.core.parameters.k:ℝ) (localReplay451_model.core.parameters.A:ℝ)
      (localReplay451_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay451_model.core.orders localReplay451_model.core.signs)
    (floor : ∀ i : Fin 3,(63/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (pairFloor0 : ∀ i : Fin 3,
      (((45561923/305060200:ℚ) : ℚ) : ℝ) * (Finset.univ.sum fun k => lpNorm p (pairOrbitRow P k)) -
      (((46699/15253010:ℚ) : ℚ) : ℝ) * lpNorm p (total (pairOrbitRow P)) -
      (((1/10:ℚ) : ℚ) : ℝ) * lpNorm p (pair (pairOrbitRow P) i) ≤ lpNorm p (pairOrbitRow P i))
    (pairFloor1 : ∀ i : Fin 3,
      (((948928811/7626505000:ℚ) : ℚ) : ℝ) * (Finset.univ.sum fun k => lpNorm p (pairOrbitRow P k)) -
      (((-1016801/7626505:ℚ) : ℚ) : ℝ) * lpNorm p (total (pairOrbitRow P)) -
      (((1/5:ℚ) : ℚ) : ℝ) * lpNorm p (pair (pairOrbitRow P) i) ≤ lpNorm p (pairOrbitRow P i))
    (pairFloor2 : ∀ i : Fin 3,
      (((759309547/7626505000:ℚ) : ℚ) : ℝ) * (Finset.univ.sum fun k => lpNorm p (pairOrbitRow P k)) -
      (((-4110903/15253010:ℚ) : ℚ) : ℝ) * lpNorm p (total (pairOrbitRow P)) -
      (((3/10:ℚ) : ℚ) : ℝ) * lpNorm p (pair (pairOrbitRow P) i) ≤ lpNorm p (pairOrbitRow P i))
    (region : ((tailRatioRanges (1:ℚ)).bisect 1 false true).Contains (pairOrbitRow P) localReplay451_model.core.orders localReplay451_model.core.signs) : False := by
  have hA : (localReplay451_model.core.parameters.A:ℝ)<3 := by
    change (((2525301/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<localReplay451_model.core.parameters.k := by
    change (1:ℝ)<(((27331/25000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<localReplay451_model.core.parameters.d := by
    change (0:ℝ)<(((693361/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay451_model.core.parameters.firstTail:ℝ)=(251984209979/200000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)=(251984209979/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay451_model.core.parameters.firstTail:ℝ)+(localReplay451_model.core.parameters.secondTail:ℝ)=(576899828123/400000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)+(((14586281633/80000000000:ℚ):ℚ):ℝ)=(576899828123/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (3 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(251984209979/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(3:ℚ)) ⟨251984209979, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(576899828123/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(3:ℚ)) ⟨576899828123, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay451_model.core.signs i (localReplay451_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply localReplay451_numeric300Collision95ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTfGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
  · constructor
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(45561923/305060200:ℚ),(-259498277/305060200:ℚ),(45561923/305060200:ℚ),(0:ℚ),(-1/10:ℚ),(0:ℚ),(-46699/15253010:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(45561923/305060200:ℚ),(-259498277/305060200:ℚ),(45561923/305060200:ℚ),(0:ℚ),(-1/10:ℚ),(0:ℚ),(-46699/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (45561923/305060200:ℚ) (46699/15253010:ℚ) (1/10:ℚ) 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact stationaryPairDeficitRule.sound (45561923/305060200:ℚ) (46699/15253010:ℚ) (1/10:ℚ) 1 (pairFloor0 1)
        · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(948928811/7626505000:ℚ),(-6677576189/7626505000:ℚ),(948928811/7626505000:ℚ),(0:ℚ),(-1/5:ℚ),(0:ℚ),(1016801/7626505:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(948928811/7626505000:ℚ),(-6677576189/7626505000:ℚ),(948928811/7626505000:ℚ),(0:ℚ),(-1/5:ℚ),(0:ℚ),(1016801/7626505:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (948928811/7626505000:ℚ) (-1016801/7626505:ℚ) (1/5:ℚ) 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact stationaryPairDeficitRule.sound (948928811/7626505000:ℚ) (-1016801/7626505:ℚ) (1/5:ℚ) 1 (pairFloor1 1)
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(948928811/7626505000:ℚ),(-6677576189/7626505000:ℚ),(948928811/7626505000:ℚ),(0:ℚ),(-1/5:ℚ),(0:ℚ),(1016801/7626505:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(948928811/7626505000:ℚ),(-6677576189/7626505000:ℚ),(948928811/7626505000:ℚ),(0:ℚ),(-1/5:ℚ),(0:ℚ),(1016801/7626505:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (948928811/7626505000:ℚ) (-1016801/7626505:ℚ) (1/5:ℚ) 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact stationaryPairDeficitRule.sound (948928811/7626505000:ℚ) (-1016801/7626505:ℚ) (1/5:ℚ) 1 (pairFloor1 1)
        · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
  · constructor
    · constructor
      · constructor
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(948928811/7626505000:ℚ),(-6677576189/7626505000:ℚ),(948928811/7626505000:ℚ),(0:ℚ),(-1/5:ℚ),(0:ℚ),(1016801/7626505:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(948928811/7626505000:ℚ),(-6677576189/7626505000:ℚ),(948928811/7626505000:ℚ),(0:ℚ),(-1/5:ℚ),(0:ℚ),(1016801/7626505:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (948928811/7626505000:ℚ) (-1016801/7626505:ℚ) (1/5:ℚ) 1 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact stationaryPairDeficitRule.sound (948928811/7626505000:ℚ) (-1016801/7626505:ℚ) (1/5:ℚ) 1 (pairFloor1 1)
          · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(948928811/7626505000:ℚ),(-6677576189/7626505000:ℚ),(948928811/7626505000:ℚ),(0:ℚ),(-1/5:ℚ),(0:ℚ),(1016801/7626505:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(948928811/7626505000:ℚ),(-6677576189/7626505000:ℚ),(948928811/7626505000:ℚ),(0:ℚ),(-1/5:ℚ),(0:ℚ),(1016801/7626505:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (948928811/7626505000:ℚ) (-1016801/7626505:ℚ) (1/5:ℚ) 1 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact stationaryPairDeficitRule.sound (948928811/7626505000:ℚ) (-1016801/7626505:ℚ) (1/5:ℚ) 1 (pairFloor1 1)
          · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
    · constructor
      · constructor
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
      · constructor
        · constructor
          · constructor
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
            · constructor
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
          · constructor
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
          · constructor
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
            · constructor
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
              · constructor
                · intro region
                  intro j
                  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                  change rowOk _
                  fin_cases j
                  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
                    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
                      congr 1
                      funext i
                      fin_cases i <;> decide +kernel
                    rw [h]
                    exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
                · intro region
                  intro j
                  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                  change rowOk _
                  fin_cases j
                  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
                    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
                      congr 1
                      funext i
                      fin_cases i <;> decide +kernel
                    rw [h]
                    exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000

theorem exclude300Collision95ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportCover {p : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
    (ordered : OrderedChart p (((27331/25000:ℚ):ℚ):ℝ) (((2525301/1000000:ℚ):ℚ):ℝ)
      (((693361/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,false,false],![true,false,false]])
    (floor : ∀ i : Fin 3,(63/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (pairFloor0 : ∀ i : Fin 3,
      (((45561923/305060200:ℚ) : ℚ) : ℝ) * (Finset.univ.sum fun k => lpNorm p (pairOrbitRow P k)) -
      (((46699/15253010:ℚ) : ℚ) : ℝ) * lpNorm p (total (pairOrbitRow P)) -
      (((1/10:ℚ) : ℚ) : ℝ) * lpNorm p (pair (pairOrbitRow P) i) ≤ lpNorm p (pairOrbitRow P i))
    (pairFloor1 : ∀ i : Fin 3,
      (((948928811/7626505000:ℚ) : ℚ) : ℝ) * (Finset.univ.sum fun k => lpNorm p (pairOrbitRow P k)) -
      (((-1016801/7626505:ℚ) : ℚ) : ℝ) * lpNorm p (total (pairOrbitRow P)) -
      (((1/5:ℚ) : ℚ) : ℝ) * lpNorm p (pair (pairOrbitRow P) i) ≤ lpNorm p (pairOrbitRow P i))
    (pairFloor2 : ∀ i : Fin 3,
      (((759309547/7626505000:ℚ) : ℚ) : ℝ) * (Finset.univ.sum fun k => lpNorm p (pairOrbitRow P k)) -
      (((-4110903/15253010:ℚ) : ℚ) : ℝ) * lpNorm p (total (pairOrbitRow P)) -
      (((3/10:ℚ) : ℚ) : ℝ) * lpNorm p (pair (pairOrbitRow P) i) ≤ lpNorm p (pairOrbitRow P i))
    (region : (tailRatioRanges (1:ℚ)).Contains (pairOrbitRow P) ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,false,false],![true,false,false]]) : False := by
  rcases (tailRatioRanges (1:ℚ)).covers_bisection region 1 false with region | region
  · exact exclude300Collision95ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTeGrouped4Support16 P hL hU ordered floor pairFloor0 pairFloor1 pairFloor2 region
  · exact exclude300Collision95ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTfGrouped4Support16 P hL hU ordered floor pairFloor0 pairFloor1 pairFloor2 region

end HlawkaSchatten.MiddlePrimal
end

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6
open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal.PortableBridgePair95

set_option autoImplicit false

def indices : Fin 1 → Fin 409 := ![95]

theorem exclude {p κ : ℝ} {P : PairSignMatrix} (i : Fin 1)
    (ha : (3 : ℝ) ≤ p) (hb : p ≤ (31/10 : ℝ))
    (state : GlobalPairFailure p (cyclicConstant p) κ P)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000 : ℝ) (pairOrbitRow P)
      (representativePattern (indices i)).1 (representativePattern (indices i)).2) : False := by
  have hp : 2 < p := by linarith only [ha]
  have scalar := affine_scalar_bandLower300Small3d1To31d10 p ha hb
  simp only [affineFrameK, affineScalarQ, zero_mul, sub_zero, add_zero] at scalar
  obtain ⟨hk, kBound, hq₀, hq₁, envelope, main⟩ := scalar
  have fixedLocal := orderedChart_for_certified_frame (d := (693361/1000000 : ℝ)) (by linarith only [hp])
    (hk.trans_le kBound.le).le kBound.le hq₀ hq₁ envelope (by norm_num) main ordered state.negative
  have floor (i : Fin 3) := stationaryLocalRowFloor_of_chart (r := (63/1000 : ℝ))
    hp hb hk kBound.le hq₀ hq₁ (by norm_num) (by norm_num) (by norm_num) state fixedLocal i
  have pairFloor0 (i : Fin 3) :
      (((45561923/305060200:ℚ) : ℚ) : ℝ) * (∑ k, lpNorm p (pairOrbitRow P k)) -
        (((46699/15253010:ℚ) : ℚ) : ℝ) * lpNorm p (total (pairOrbitRow P)) -
        (((1/10:ℚ) : ℚ) : ℝ) * lpNorm p (pair (pairOrbitRow P) i) ≤
        lpNorm p (pairOrbitRow P i) := by
    have exactBound := stationaryLocalPairDeficitFloor_of_chart
      (a := (45561923/305060200 : ℝ)) (d := (157200/1525301 : ℝ)) (c := (1/10 : ℝ))
      hp hb hk kBound.le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by
        intro w hw σ hs
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw hs
        rcases hw with rfl | rfl <;> rcases hs with rfl | rfl <;>
          norm_num [stationaryPairMargin, stationaryRowLoss]) state fixedLocal i
    norm_num [Rat.cast_div, Rat.cast_ofNat, Rat.cast_neg] at exactBound ⊢
    exact exactBound
  have pairFloor1 (i : Fin 3) :
      (((948928811/7626505000:ℚ) : ℚ) : ℝ) * (∑ k, lpNorm p (pairOrbitRow P k)) -
        (((-1016801/7626505:ℚ) : ℚ) : ℝ) * lpNorm p (total (pairOrbitRow P)) -
        (((1/5:ℚ) : ℚ) : ℝ) * lpNorm p (pair (pairOrbitRow P) i) ≤
        lpNorm p (pairOrbitRow P i) := by
    have exactBound := stationaryLocalPairDeficitFloor_of_chart
      (a := (948928811/7626505000 : ℝ)) (d := (101700/1525301 : ℝ)) (c := (1/5 : ℝ))
      hp hb hk kBound.le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by
        intro w hw σ hs
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw hs
        rcases hw with rfl | rfl <;> rcases hs with rfl | rfl <;>
          norm_num [stationaryPairMargin, stationaryRowLoss]) state fixedLocal i
    norm_num [Rat.cast_div, Rat.cast_ofNat, Rat.cast_neg] at exactBound ⊢
    exact exactBound
  have pairFloor2 (i : Fin 3) :
      (((759309547/7626505000:ℚ) : ℚ) : ℝ) * (∑ k, lpNorm p (pairOrbitRow P k)) -
        (((-4110903/15253010:ℚ) : ℚ) : ℝ) * lpNorm p (total (pairOrbitRow P)) -
        (((3/10:ℚ) : ℚ) : ℝ) * lpNorm p (pair (pairOrbitRow P) i) ≤
        lpNorm p (pairOrbitRow P i) := by
    have exactBound := stationaryLocalPairDeficitFloor_of_chart
      (a := (759309547/7626505000 : ℝ)) (d := (46500/1525301 : ℝ)) (c := (3/10 : ℝ))
      hp hb hk kBound.le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by
        intro w hw σ hs
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw hs
        rcases hw with rfl | rfl <;> rcases hs with rfl | rfl <;>
          norm_num [stationaryPairMargin, stationaryRowLoss]) state fixedLocal i
    norm_num [Rat.cast_div, Rat.cast_ofNat, Rat.cast_neg] at exactBound ⊢
    exact exactBound
  have fixed := fixedLocal
  rw [show (3 : ℝ) * (841767/1000000 : ℝ) = (2525301/1000000 : ℝ) by norm_num] at fixed
  have ranges := signed310TailRanges (ρ := 1) fixed (fun j =>
    by simpa only [Rat.cast_one, one_mul] using (fixed.ordered j).2.2)
  fin_cases i
  · change OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) (pairOrbitRow P)
      (representativePattern (95 : Fin 409)).1 (representativePattern (95 : Fin 409)).2 at fixed
    change (tailRatioRanges (1 : ℚ)).Contains (pairOrbitRow P) (representativePattern (95 : Fin 409)).1 (representativePattern (95 : Fin 409)).2 at ranges
    have pattern : representativePattern (95 : Fin 409) = (![![0,1,2],![0,1,2],![1,2,0]], ![![true,true,true],![true,false,false],![true,false,false]]) := by decide +kernel
    rw [pattern] at fixed ranges
    exact exclude300Collision95ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportCover P ha hb
      (by simpa only [Rat.cast_div, Rat.cast_ofNat] using fixed) floor pairFloor0 pairFloor1 pairFloor2 ranges

end HlawkaSchatten.MiddlePrimal.PortableBridgePair95

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal

theorem solution (p : ℝ) (ha : 3 ≤ p) (hb : p ≤ 31/10) (j : Fin 1) :
    Lower300Adverse p ((![95] : Fin 1 → Fin 409) j) := by
  intro κ P _ state chart
  exact PortableBridgePair95.exclude j ha hb state chart

#print axioms solution
