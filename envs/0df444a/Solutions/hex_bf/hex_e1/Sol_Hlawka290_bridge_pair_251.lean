-- Prove2me | solution 1 for Hlawka290.bridge_pair_251
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-05T17:55:07.161475+00:00
-- url     : https://prove2.me/submissions/90b979d4-9f72-451c-a331-fa9da956bb2d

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

private def localReplay460_supportWords : Array ℕ := #[671876866417539247709264136362865844306550672077694070027748458643550087176792916044195582657476741052671078464205032118941115053393452455873551498556178199267222262228391974292880411599893954039195529753432425908536916581491713631032205695599430980333399737178454320379186541104066680415700219742369986674665287686326905694375029663133129106290130105999154417317623392080458591931592064202627979403852328137919367,
  653621012511086344153020735086824849489242278985363478045780953366826945067722140000676375268565824973926445918578086847503511569648625227073885362067793988537360791666591603340856053433844310617194366682060614019949940331905052539057091445189365710950621025042101369036364187198623866938004262677991059105331675578444339377029948990260280837235964645384207051126759063423706829247944501500215932356797227025917836,
  480949995697139007608910397284749568310693193826804100015341728047323292159055099396540346678821941656635702116644991745742083264489657942448841423396328108717471323187913417756389838264180158794693256218346218034044277609197977043951037489893632606623292375562701593038705368224254696425138867384264421814896712268998750343083594446733988885243574328630242222465254127578559913894032112390112833546213153381084888,
  620564499943449225753856685436218477043578328007370502917433868048840794057128215076923162245162562509447947516591885000024694892458970301486689316939151885610014777836305261849172730437027906127070867707063057327104973268516872847179446698999113913923109620422977622338239193267577120881799204339096330518402426711318776743528772714157262851005743715447209569425247117992095426072099713942526905834000489016955846,
  126730825062632505080659204517894687006534521182211631222150590442084932681742254700687547604954241960888616758888608504553443005785626231487896218926640312]

private def localReplay460_model : ClippedChartReplay 64 70 14 0 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![0,2,1],![1,2,0]],![![true,true,true],![true,false,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (31/21:ℚ) localReplay460_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(51814396473/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9434026652953/10000000000000:ℚ),(617787743521/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9703209677687/10000000000000:ℚ),(348604718787/2500000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(10772173450161/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7121851197247/10000000000000:ℚ),(1639283959007/2500000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(3/8:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(385181622357/400000000000:ℚ),(422273837549/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(3/8:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1226235697303/1250000000000:ℚ),(4838576361/50000000000:ℚ),(83550496187/1875000000000:ℚ)⟩⟩,⟨⟨(3/8:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9489857876213/10000000000000:ℚ),(113820154881/625000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2050406932893/2500000000000:ℚ),(2198791383689/5000000000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7792179692861/10000000000000:ℚ),(1630149639/3125000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8711550119403/10000000000000:ℚ),(844434497929/2500000000000:ℚ),(1017316715621/7500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(718178295591/1000000000000:ℚ),(1058091317/1953125000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5781194206019/10000000000000:ℚ),(5463659407171/7500000000000:ℚ),(1017316715621/7500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(527343750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(527343750001/10000000000000:ℚ),(527343750001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(527343750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(527343750001/10000000000000:ℚ),(527343750001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(527343750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(527343750001/10000000000000:ℚ),(527343750001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def localReplay460_tree : ScopedClippedTree 70 14 :=
  .split 1 false
  (.split 2 false
  (.split 0 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1428983337854376500304377439717309951016889586517357416883932981797899987814293103406448136386661647209032241469091677686248836750139809437300085751359861101392499641219663360038448064726244453504850007466002538677599569583805940307704297032757378 (-135423837457377199101791991/38132525000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1453556169198381911579566445490410453829183285751589197029964079171489812811290839288981775608379992438603996947920297742950891584700614564445615589331921922179907187968527975290158568631859459231584560081839232541406434884021325577379136402424066 (-883678534510310208969/250000000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3000896371813825231217408619487309898582672935731602937054549998954218467215026418505873603476216978819797468399393797156696736237572844191279512844611310858848009770148660490887958940579505359343138988066682720777582085972649051358910722332676226 (-263597489726361105999099/76265050000000000000000:ℚ) true)))
  (.split 0 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 482510027608828281794884383915102830545610128782916395031040195552372155742203530799542094202116641745554069508585098982601639709183743944696042451587125651874841208680711378877416821501363275048749921128168670598837875373194451863937987434147970 (-2714589186640268408246738151/762650500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 765571459887461029697130612117186039822615387084698818949864075922605321925084442421416497571346809486496681666657076359018161044686291668012078993101156831525269696684836863365488403109163513495585268121513900441654285179798387648415316153078022 (-354611806005975129483/100000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1171091420023766171821633589333741398644363409758267082704616095139710016750211151286422832520069130946794638668616133827209177757928482095292069118869691353730871413110614825167574321774807025067191954090258004458638947913866544701382431750996232 (-2712731384371671002280488937/762650500000000000000000000:ℚ) true))))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 801655159521676683145291025185059969550238710361635625005203911302663782535818524053249600462371565316491732653015717900570485240614467974790849292204709082988732096403381398868473753998644206707093730617938105907261965074456234185147185752318082 (-168250127867089403918996583/47665656250000000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-259498277/305060200:ℚ),(45561923/305060200:ℚ),(45561923/305060200:ℚ),(-1/10:ℚ),(0:ℚ),(0:ℚ),(-46699/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3090262169167467739640463986930434217383612252287558343820434536072067255659060656282934314169886529515343260882714963026187410856857216724757532612789476223196643633971933553845309629434822708269571937304457012804375498309585085730637720561336450 (-889815651011406593151/250000000000000000000:ℚ) true))
  (.split 2 false
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-259498277/305060200:ℚ),(45561923/305060200:ℚ),(45561923/305060200:ℚ),(-1/10:ℚ),(0:ℚ),(0:ℚ),(-46699/15253010:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6677576189/7626505000:ℚ),(948928811/7626505000:ℚ),(948928811/7626505000:ℚ),(-1/5:ℚ),(0:ℚ),(0:ℚ),(1016801/7626505:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 2503022562450006222412804401468678314431369462488218434771916089826045262882205079238662009194885957978310284205270672329019574711370121570227978334633830004197473322384830227957301268374231975047162036112171625991740789771518040757704477383069953 (-135005860016971746656500203/38132525000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-259498277/305060200:ℚ),(45561923/305060200:ℚ),(45561923/305060200:ℚ),(-1/10:ℚ),(0:ℚ),(0:ℚ),(-46699/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3082748332731935438427705534495891734960302338533381227022222357666730657180628875363829083476949903634012078345505144284013258789434824510150438301883565247231300317504073824361410851162475109254029926446988202106196856692976466210546016850108546 (-270787328303578188838980127/76265050000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-259498277/305060200:ℚ),(45561923/305060200:ℚ),(45561923/305060200:ℚ),(-1/10:ℚ),(0:ℚ),(0:ℚ),(-46699/15253010:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6677576189/7626505000:ℚ),(948928811/7626505000:ℚ),(948928811/7626505000:ℚ),(-1/5:ℚ),(0:ℚ),(0:ℚ),(1016801/7626505:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 1934193395675589165655240260534738873963380037364216044639512264490251170934770144632663389592321281329499784105873251701123411173772785056142337792468399961417571973608491776840645797673732317805132449824511735440286743989166993318246119709978881 (-444093464972907043933/125000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-259498277/305060200:ℚ),(45561923/305060200:ℚ),(45561923/305060200:ℚ),(-1/10:ℚ),(0:ℚ),(0:ℚ),(-46699/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2691474403102958619977860098422436721448105851777085202289204368865441627447612229294576491496418396262102060378139511405392724366507305206240781891235753208773330457858069522044636669905074994589873511984910367806654871452393464621851242904494337 (-2706773011774044859861603537/762650500000000000000000000:ℚ) true)))))

private theorem localReplay460_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay460_model.capPower j) (localReplay460_model.caps j) (3:ℚ) := by
  decide +kernel

private def localReplay460_directCaps : Array ℕ := #[1152931186905237223, 1551485113108991068275, 286078674944521399011108, 272588106148947897246647, 2812925459036448182212, 3014385491263124219481, 1575647513275502257495, 3250015077521377356340, 2307824846241109844910, 1261782625371262827849, 5745885504986195954198, 7217126642469427894469, 7538300332324318407279, 292120632407831048012297, 1442041794279452185879229, 54572749032473624076385, 27537016014719052, 18972668995095258766828, 700210001781455322690155, 775614941367352630916960, 27337642566564276900086, 711714483370756395495463, 21868038815681367456309, 540472063058004104061826, 569727013533333404392890, 21381668115097018076315, 42567807549487702656863, 313474548004256629623263, 565668026766371630838185, 32269660471085401193663, 72238351863174827812106, 31052122069916853528302, 405631184459119037504877, 33102177907690538389759, 382055308811367446527700, 31519721073131912462906, 666585749482759163233591, 11299549666366146940771, 707865292929684356479860, 20595087371086993595742, 645284067811852770714021, 501882011007245792892, 266875579159692219255101, 269334507419144394896299, 226857087185985742884804, 619840180341306252189, 368188122337686273574841, 189068427456880417646839, 166753504814370183924348, 568269216505483998624947, 836787292878869102387, 288430643057196617851441, 612933566090929722, 574116528185684241051785, 22574576533309804234715, 408343234357406389560163, 359239767199021351363184, 3559766306447509714074, 641558144355152996346915, 90504774080174243064, 579907688983888021399086, 272464697695466556445062, 4306919060200024044570, 2031916601763121541225, 2154031063879259261999, 815644861144416577624820, 860259933176100470902659, 798642746863144929933785, 230803096994094396261456, 818007846421073931660023]

private def localReplay460_directCoeff (j : Fin 70) (i : Fin 3) : ℤ :=
  let code := localReplay460_supportWords[j.val/16]! >>> (86*(j.val%16))
  (((code >>> (2+28*i.val)) % (2^28)):ℤ)-100000000

private def localReplay460_directUpper (j : Fin 70) (i : Fin 3) : ℕ :=
  (localReplay460_directCaps[j.val]! >>> (27*i.val)) % (2^27)

private abbrev localReplay460_directValid (j : Fin 70) : Prop :=
  (∀ i : Fin 3, (localReplay460_directCoeff j i).natAbs≤100000000 ∧
    (localReplay460_directCoeff j i).natAbs^31≤(100000000:ℕ)^10*(localReplay460_directUpper j i)^21) ∧
  localReplay460_directUpper j 0 + localReplay460_directUpper j 1 + localReplay460_directUpper j 2≤100000000

private def localReplay460_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤70) (j : Fin n) :
    Fin 70 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay460_supportThrough32 : ∀ j : Fin 32,localReplay460_directValid (localReplay460_supportIndex 0 (by decide) j) := by
  decide +kernel

private theorem localReplay460_supportThrough64 : ∀ j : Fin 32,localReplay460_directValid (localReplay460_supportIndex 32 (by decide) j) := by
  decide +kernel

private theorem localReplay460_supportThrough70 : ∀ j : Fin 6,localReplay460_directValid (localReplay460_supportIndex 64 (by decide) j) := by
  decide +kernel

private theorem localReplay460_support_checked : ∀ j,localReplay460_directValid j := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay460_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay460_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h64 : j.val<64
  · let offset : Fin 32 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay460_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay460_supportThrough64 offset
    rwa [atIndex] at valid
  by_cases h70 : j.val<70
  · let offset : Fin 6 := ⟨j.val-64,by omega⟩
    have atIndex : localReplay460_supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := localReplay460_supportThrough70 offset
    rwa [atIndex] at valid
  omega

private def localReplay460_packedTree0 : ScopedClippedTree 70 14 :=
  .split 0 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1428983337854376500304377439717309951016889586517357416883932981797899987814293103406448136386661647209032241469091677686248836750139809437300085751359861101392499641219663360038448064726244453504850007466002538677599569583805940307704297032757378 (-135423837457377199101791991/38132525000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1453556169198381911579566445490410453829183285751589197029964079171489812811290839288981775608379992438603996947920297742950891584700614564445615589331921922179907187968527975290158568631859459231584560081839232541406434884021325577379136402424066 (-883678534510310208969/250000000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3000896371813825231217408619487309898582672935731602937054549998954218467215026418505873603476216978819797468399393797156696736237572844191279512844611310858848009770148660490887958940579505359343138988066682720777582085972649051358910722332676226 (-263597489726361105999099/76265050000000000000000:ℚ) true))

private theorem localReplay460_packedTree0OK : localReplay460_packedTree0.check localReplay460_model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  decide +kernel

private def localReplay460_packedTree1 : ScopedClippedTree 70 14 :=
  .split 0 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 482510027608828281794884383915102830545610128782916395031040195552372155742203530799542094202116641745554069508585098982601639709183743944696042451587125651874841208680711378877416821501363275048749921128168670598837875373194451863937987434147970 (-2714589186640268408246738151/762650500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 765571459887461029697130612117186039822615387084698818949864075922605321925084442421416497571346809486496681666657076359018161044686291668012078993101156831525269696684836863365488403109163513495585268121513900441654285179798387648415316153078022 (-354611806005975129483/100000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1171091420023766171821633589333741398644363409758267082704616095139710016750211151286422832520069130946794638668616133827209177757928482095292069118869691353730871413110614825167574321774807025067191954090258004458638947913866544701382431750996232 (-2712731384371671002280488937/762650500000000000000000000:ℚ) true))))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 801655159521676683145291025185059969550238710361635625005203911302663782535818524053249600462371565316491732653015717900570485240614467974790849292204709082988732096403381398868473753998644206707093730617938105907261965074456234185147185752318082 (-168250127867089403918996583/47665656250000000000000000:ℚ) true))

private theorem localReplay460_packedTree1OK : localReplay460_packedTree1.check localReplay460_model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def localReplay460_packedTree2 : ScopedClippedTree 70 14 :=
  .split 2 false localReplay460_packedTree0 localReplay460_packedTree1

private theorem localReplay460_packedTree2OK : localReplay460_packedTree2.check localReplay460_model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay460_packedTree0OK,localReplay460_packedTree1OK⟩

private def localReplay460_packedTree3 : ScopedClippedTree 70 14 :=
  .leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-259498277/305060200:ℚ),(45561923/305060200:ℚ),(45561923/305060200:ℚ),(-1/10:ℚ),(0:ℚ),(0:ℚ),(-46699/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3090262169167467739640463986930434217383612252287558343820434536072067255659060656282934314169886529515343260882714963026187410856857216724757532612789476223196643633971933553845309629434822708269571937304457012804375498309585085730637720561336450 (-889815651011406593151/250000000000000000000:ℚ) true)

private theorem localReplay460_packedTree3OK : localReplay460_packedTree3.check localReplay460_model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def localReplay460_packedTree4 : ScopedClippedTree 70 14 :=
  .split 2 false
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-259498277/305060200:ℚ),(45561923/305060200:ℚ),(45561923/305060200:ℚ),(-1/10:ℚ),(0:ℚ),(0:ℚ),(-46699/15253010:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6677576189/7626505000:ℚ),(948928811/7626505000:ℚ),(948928811/7626505000:ℚ),(-1/5:ℚ),(0:ℚ),(0:ℚ),(1016801/7626505:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 2503022562450006222412804401468678314431369462488218434771916089826045262882205079238662009194885957978310284205270672329019574711370121570227978334633830004197473322384830227957301268374231975047162036112171625991740789771518040757704477383069953 (-135005860016971746656500203/38132525000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-259498277/305060200:ℚ),(45561923/305060200:ℚ),(45561923/305060200:ℚ),(-1/10:ℚ),(0:ℚ),(0:ℚ),(-46699/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3082748332731935438427705534495891734960302338533381227022222357666730657180628875363829083476949903634012078345505144284013258789434824510150438301883565247231300317504073824361410851162475109254029926446988202106196856692976466210546016850108546 (-270787328303578188838980127/76265050000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-259498277/305060200:ℚ),(45561923/305060200:ℚ),(45561923/305060200:ℚ),(-1/10:ℚ),(0:ℚ),(0:ℚ),(-46699/15253010:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6677576189/7626505000:ℚ),(948928811/7626505000:ℚ),(948928811/7626505000:ℚ),(-1/5:ℚ),(0:ℚ),(0:ℚ),(1016801/7626505:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 1934193395675589165655240260534738873963380037364216044639512264490251170934770144632663389592321281329499784105873251701123411173772785056142337792468399961417571973608491776840645797673732317805132449824511735440286743989166993318246119709978881 (-444093464972907043933/125000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-259498277/305060200:ℚ),(45561923/305060200:ℚ),(45561923/305060200:ℚ),(-1/10:ℚ),(0:ℚ),(0:ℚ),(-46699/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2691474403102958619977860098422436721448105851777085202289204368865441627447612229294576491496418396262102060378139511405392724366507305206240781891235753208773330457858069522044636669905074994589873511984910367806654871452393464621851242904494337 (-2706773011774044859861603537/762650500000000000000000000:ℚ) true)))

private theorem localReplay460_packedTree4OK : localReplay460_packedTree4.check localReplay460_model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false true)=true := by
  decide +kernel

private def localReplay460_packedTree5 : ScopedClippedTree 70 14 :=
  .split 2 false localReplay460_packedTree3 localReplay460_packedTree4

private theorem localReplay460_packedTree5OK : localReplay460_packedTree5.check localReplay460_model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay460_packedTree3OK,localReplay460_packedTree4OK⟩

private def localReplay460_packedTree6 : ScopedClippedTree 70 14 :=
  .split 1 false localReplay460_packedTree2 localReplay460_packedTree5

private theorem localReplay460_packedTree6OK : localReplay460_packedTree6.check localReplay460_model ((tailRatioRanges (1:ℚ)).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay460_packedTree2OK,localReplay460_packedTree5OK⟩

private theorem localReplay460_tree_checked : localReplay460_tree.check localReplay460_model ((tailRatioRanges (1:ℚ)).bisect 0 false false)=true := by
  rw [show localReplay460_tree=localReplay460_packedTree6 from rfl]
  exact localReplay460_packedTree6OK

private theorem localReplay460_scoped_sound_of_rows {n ns nc : ℕ} {M : ClippedChartReplay n ns nc 0}
    {p : ℝ} {a : ℚ} {X : Matrix3} (base : ClippedRowsHold M p a X) {R : RatioRanges}
    (hR : R.Contains X M.core.orders M.core.signs) (localReplay460_tree : ScopedClippedTree ns nc)
    (banks : localReplay460_tree.BanksSound M p X R) (checking : localReplay460_tree.check M R=true) : False := by
  induction localReplay460_tree generalizing R with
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

private theorem localReplay460_numeric300Collision251ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTaGrouped4Support16 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay460_model.core.parameters p X localReplay460_model.core.orders localReplay460_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay460_model.core.signs i (localReplay460_model.core.orders i 0))
    (bank : localReplay460_tree.BanksSound localReplay460_model p X ((tailRatioRanges (1:ℚ)).bisect 0 false false))
    (ranges : ((tailRatioRanges (1:ℚ)).bisect 0 false false).Contains X localReplay460_model.core.orders localReplay460_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(3 : ℝ) by norm_num).trans_le hL
  have hCore : ClippedRowsHold localReplay460_model p (3:ℚ) X := by
    refine ⟨chart,by norm_num,(by simpa using hL),localReplay460_cap_checked,mainPos,fun j => Fin.elim0 j,?_,?_⟩
    · simp only [localReplay460_model,asRow,Row.eval]
      simp
    · intro j
      apply lpSupportRow_of_norm_support
      intro x
      have h := localReplay460_support_checked j
      have power (i : Fin 3) :
          (localReplay460_directCoeff j i).natAbs^31 * (100000000:ℕ)^21 ≤
            (localReplay460_directUpper j i)^21 * (100000000:ℕ)^31 := by
        have H := Nat.mul_le_mul_right ((100000000:ℕ)^21) (h.1 i).2
        convert H using 1
        rw [show (31:ℕ)=10+21 from rfl,pow_add]
        ac_rfl
      have bound := integer_support_interval (b := (31/10:ℝ)) (m := 31) (n := 21) (D := 100000000)
        (by norm_num) (by norm_num) pPositive (by norm_num) hU (by norm_num)
        (localReplay460_directCoeff j) (localReplay460_directUpper j) (fun i => (h.1 i).1) power h.2 x
      change (∑ i : Fin 3, (((localReplay460_directCoeff j i : ℚ)/100000000 : ℚ) : ℝ)*x i) ≤ lpNorm p x
      norm_num only [Nat.cast_ofNat] at bound
      simpa only [Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat] using bound
  exact localReplay460_scoped_sound_of_rows hCore ranges localReplay460_tree bank localReplay460_tree_checked

theorem exclude300Collision251ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTaGrouped4Support16 {p : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
    (ordered : OrderedChart p (localReplay460_model.core.parameters.k:ℝ) (localReplay460_model.core.parameters.A:ℝ)
      (localReplay460_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay460_model.core.orders localReplay460_model.core.signs)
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
    (region : ((tailRatioRanges (1:ℚ)).bisect 0 false false).Contains (pairOrbitRow P) localReplay460_model.core.orders localReplay460_model.core.signs) : False := by
  have hA : (localReplay460_model.core.parameters.A:ℝ)<3 := by
    change (((2525301/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<localReplay460_model.core.parameters.k := by
    change (1:ℝ)<(((27331/25000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<localReplay460_model.core.parameters.d := by
    change (0:ℝ)<(((693361/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay460_model.core.parameters.firstTail:ℝ)=(251984209979/200000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)=(251984209979/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay460_model.core.parameters.firstTail:ℝ)+(localReplay460_model.core.parameters.secondTail:ℝ)=(576899828123/400000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)+(((14586281633/80000000000:ℚ):ℚ):ℝ)=(576899828123/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (3 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(251984209979/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(3:ℚ)) ⟨251984209979, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(576899828123/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(3:ℚ)) ⟨576899828123, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay460_model.core.signs i (localReplay460_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply localReplay460_numeric300Collision251ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTaGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
  · constructor
    · constructor
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 (pairFloor2 0)
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 (pairFloor2 0)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 (pairFloor2 0)
    · constructor
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 (pairFloor2 0)
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 (pairFloor2 0)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 (pairFloor2 0)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 (pairFloor2 0)
  · constructor
    · intro region
      intro j
      let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
      change rowOk _
      fin_cases j
      · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-259498277/305060200:ℚ),(45561923/305060200:ℚ),(45561923/305060200:ℚ),(-1/10:ℚ),(0:ℚ),(0:ℚ),(-46699/15253010:ℚ)]) (0:ℚ))
        have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-259498277/305060200:ℚ),(45561923/305060200:ℚ),(45561923/305060200:ℚ),(-1/10:ℚ),(0:ℚ),(0:ℚ),(-46699/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (45561923/305060200:ℚ) (46699/15253010:ℚ) (1/10:ℚ) 0 := by
          congr 1
          funext i
          fin_cases i <;> decide +kernel
        rw [h]
        exact stationaryPairDeficitRule.sound (45561923/305060200:ℚ) (46699/15253010:ℚ) (1/10:ℚ) 0 (pairFloor0 0)
    · constructor
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-259498277/305060200:ℚ),(45561923/305060200:ℚ),(45561923/305060200:ℚ),(-1/10:ℚ),(0:ℚ),(0:ℚ),(-46699/15253010:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-259498277/305060200:ℚ),(45561923/305060200:ℚ),(45561923/305060200:ℚ),(-1/10:ℚ),(0:ℚ),(0:ℚ),(-46699/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (45561923/305060200:ℚ) (46699/15253010:ℚ) (1/10:ℚ) 0 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact stationaryPairDeficitRule.sound (45561923/305060200:ℚ) (46699/15253010:ℚ) (1/10:ℚ) 0 (pairFloor0 0)
          · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6677576189/7626505000:ℚ),(948928811/7626505000:ℚ),(948928811/7626505000:ℚ),(-1/5:ℚ),(0:ℚ),(0:ℚ),(1016801/7626505:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6677576189/7626505000:ℚ),(948928811/7626505000:ℚ),(948928811/7626505000:ℚ),(-1/5:ℚ),(0:ℚ),(0:ℚ),(1016801/7626505:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (948928811/7626505000:ℚ) (-1016801/7626505:ℚ) (1/5:ℚ) 0 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact stationaryPairDeficitRule.sound (948928811/7626505000:ℚ) (-1016801/7626505:ℚ) (1/5:ℚ) 0 (pairFloor1 0)
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-259498277/305060200:ℚ),(45561923/305060200:ℚ),(45561923/305060200:ℚ),(-1/10:ℚ),(0:ℚ),(0:ℚ),(-46699/15253010:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-259498277/305060200:ℚ),(45561923/305060200:ℚ),(45561923/305060200:ℚ),(-1/10:ℚ),(0:ℚ),(0:ℚ),(-46699/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (45561923/305060200:ℚ) (46699/15253010:ℚ) (1/10:ℚ) 0 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact stationaryPairDeficitRule.sound (45561923/305060200:ℚ) (46699/15253010:ℚ) (1/10:ℚ) 0 (pairFloor0 0)
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-259498277/305060200:ℚ),(45561923/305060200:ℚ),(45561923/305060200:ℚ),(-1/10:ℚ),(0:ℚ),(0:ℚ),(-46699/15253010:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-259498277/305060200:ℚ),(45561923/305060200:ℚ),(45561923/305060200:ℚ),(-1/10:ℚ),(0:ℚ),(0:ℚ),(-46699/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (45561923/305060200:ℚ) (46699/15253010:ℚ) (1/10:ℚ) 0 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact stationaryPairDeficitRule.sound (45561923/305060200:ℚ) (46699/15253010:ℚ) (1/10:ℚ) 0 (pairFloor0 0)
          · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6677576189/7626505000:ℚ),(948928811/7626505000:ℚ),(948928811/7626505000:ℚ),(-1/5:ℚ),(0:ℚ),(0:ℚ),(1016801/7626505:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6677576189/7626505000:ℚ),(948928811/7626505000:ℚ),(948928811/7626505000:ℚ),(-1/5:ℚ),(0:ℚ),(0:ℚ),(1016801/7626505:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (948928811/7626505000:ℚ) (-1016801/7626505:ℚ) (1/5:ℚ) 0 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact stationaryPairDeficitRule.sound (948928811/7626505000:ℚ) (-1016801/7626505:ℚ) (1/5:ℚ) 0 (pairFloor1 0)
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-259498277/305060200:ℚ),(45561923/305060200:ℚ),(45561923/305060200:ℚ),(-1/10:ℚ),(0:ℚ),(0:ℚ),(-46699/15253010:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-259498277/305060200:ℚ),(45561923/305060200:ℚ),(45561923/305060200:ℚ),(-1/10:ℚ),(0:ℚ),(0:ℚ),(-46699/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (45561923/305060200:ℚ) (46699/15253010:ℚ) (1/10:ℚ) 0 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact stationaryPairDeficitRule.sound (45561923/305060200:ℚ) (46699/15253010:ℚ) (1/10:ℚ) 0 (pairFloor0 0)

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

private def localReplay461_supportWords : Array ℕ := #[571906292504839696814943808037465051129202332314585797364308081043772812319771761086362029729524151975133716354127470897794401147693655909194208985532759797735165568077721618625744598664432990732367913331864267150194799996494060751540999973638683223535305451834547753403717292771524651361946364006848803916441843324774941560702933789648565574516544549793540496693004027975960466043281786191510759253731479495550111,
  113200318776694962229737814107506071742116970320890608748448397256463262003185693243109275242201869621596522382017268355824126607677322328640027796286216457796035640108011363718722982097551954081338301309578717853801338964253804111654120433047261818774246685358200153172126811263020755765304847077004142628172881562295086728931264701405296468555848959530360538078817875385241460295482818395892301939403474673343891]

private def localReplay461_model : ClippedChartReplay 64 32 7 0 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![0,2,1],![1,2,0]],![![true,true,true],![true,false,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (31/21:ℚ) localReplay461_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7792179692861/10000000000000:ℚ),(1630149639/3125000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8711550119403/10000000000000:ℚ),(844434497929/2500000000000:ℚ),(1017316715621/7500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2050406932893/2500000000000:ℚ),(2198791383689/5000000000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(718178295591/1000000000000:ℚ),(1058091317/1953125000:ℚ),(40038613721/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6125338482173/10000000000000:ℚ),(645622715167/1250000000000:ℚ),(1566087749783/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(718178295591/1000000000000:ℚ),(1058091317/1953125000:ℚ),(14586281633/80000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def localReplay461_tree : ScopedClippedTree 32 7 :=
  .split 0 false
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2085994468951286144874278835202680358614271731736562314920091467098178083950876988193288642259333759409942906015265195833647908100023439655640545109117783836641018163839379889287121695194949553034056416879706404149561856516114311862445567974686976 (-2699966945641356835362217151/762650500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-259498277/305060200:ℚ),(45561923/305060200:ℚ),(45561923/305060200:ℚ),(-1/10:ℚ),(0:ℚ),(0:ℚ),(-46699/15253010:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6677576189/7626505000:ℚ),(948928811/7626505000:ℚ),(948928811/7626505000:ℚ),(-1/5:ℚ),(0:ℚ),(0:ℚ),(1016801/7626505:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 3060952390789116606991107453989969670376838397661717151452576844037406640260757667937933214855474446681637894426735891213622386567114325076399463306713959178079834736474066303081415750902673725675910197038640486354240412765700170580014546912379137 (-336090968614356551334431019/95331312500000000000000000:ℚ) true)))
  (.split 1 false
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2736924865777105468907648713425167680760718902855211395027471791554548498625996997275746229017351168854911499509814065487048659358898093645078257633704622284010887247857298554837353182263902371755939730091072515361109388229462679341384067833307396 (-2657175514418328394881680247/762650500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3035547750691540935070431678935221625096305158262126332040511559371922458193311422116451339873159136255392342247543928517299315170047327918145392012098018078429078764177692592593378042117619951056647297959585237754258630720973743557812455700959361 (-1748122151851188192129/500000000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2994018028410064390637691320998961872770463638917078153910288014302529090807203835527231069738027800444123526331516710869228430295386037351445810100307325410471962086101969911610542419028139377094353837872933740396425386599425077007347502966042753 (-5426419512024227583951321/1525301000000000000000000:ℚ) true)))

private theorem localReplay461_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay461_model.capPower j) (localReplay461_model.caps j) (3:ℚ) := by
  decide +kernel

private def localReplay461_directCaps : Array ℕ := #[79157630124624383077494, 316324777700215393367525, 240467749493431849468074, 35225687263892098019417, 648647979425014781, 181431737455762341790741, 1970093696728939745350, 154632319336965257292764, 1595323280648088165210, 166753504814370183924348, 1212349945951626622911500, 352590814779639254564041, 1008016892454985279189, 475818316885430905216594, 78173572575401177262621, 34890989993577063053955, 15991602234941852099596, 102916397362862906462697, 30641885090177954754889, 672951203345489923891, 193063454881209444813570, 264870629993056194807842, 293866909279265873853085, 463850971387065787081446, 255801947778759253767549, 109068902456295560542296, 224988636799824046734489, 1389378594789472722101, 275135504352582822922995, 27631625610964602562519, 11243891399252633681162, 1333703165493601296443737]

private def localReplay461_directCoeff (j : Fin 32) (i : Fin 3) : ℤ :=
  let code := localReplay461_supportWords[j.val/16]! >>> (86*(j.val%16))
  (((code >>> (2+28*i.val)) % (2^28)):ℤ)-100000000

private def localReplay461_directUpper (j : Fin 32) (i : Fin 3) : ℕ :=
  (localReplay461_directCaps[j.val]! >>> (27*i.val)) % (2^27)

private abbrev localReplay461_directValid (j : Fin 32) : Prop :=
  (∀ i : Fin 3, (localReplay461_directCoeff j i).natAbs≤100000000 ∧
    (localReplay461_directCoeff j i).natAbs^31≤(100000000:ℕ)^10*(localReplay461_directUpper j i)^21) ∧
  localReplay461_directUpper j 0 + localReplay461_directUpper j 1 + localReplay461_directUpper j 2≤100000000

private theorem localReplay461_support_checked : ∀ j,localReplay461_directValid j := by
  decide +kernel

private def localReplay461_packedTree0 : ScopedClippedTree 32 7 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2085994468951286144874278835202680358614271731736562314920091467098178083950876988193288642259333759409942906015265195833647908100023439655640545109117783836641018163839379889287121695194949553034056416879706404149561856516114311862445567974686976 (-2699966945641356835362217151/762650500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-259498277/305060200:ℚ),(45561923/305060200:ℚ),(45561923/305060200:ℚ),(-1/10:ℚ),(0:ℚ),(0:ℚ),(-46699/15253010:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6677576189/7626505000:ℚ),(948928811/7626505000:ℚ),(948928811/7626505000:ℚ),(-1/5:ℚ),(0:ℚ),(0:ℚ),(1016801/7626505:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 3060952390789116606991107453989969670376838397661717151452576844037406640260757667937933214855474446681637894426735891213622386567114325076399463306713959178079834736474066303081415750902673725675910197038640486354240412765700170580014546912379137 (-336090968614356551334431019/95331312500000000000000000:ℚ) true))

private theorem localReplay461_packedTree0OK : localReplay461_packedTree0.check localReplay461_model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 false false)=true := by
  decide +kernel

private def localReplay461_packedTree1 : ScopedClippedTree 32 7 :=
  .split 1 false
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2736924865777105468907648713425167680760718902855211395027471791554548498625996997275746229017351168854911499509814065487048659358898093645078257633704622284010887247857298554837353182263902371755939730091072515361109388229462679341384067833307396 (-2657175514418328394881680247/762650500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3035547750691540935070431678935221625096305158262126332040511559371922458193311422116451339873159136255392342247543928517299315170047327918145392012098018078429078764177692592593378042117619951056647297959585237754258630720973743557812455700959361 (-1748122151851188192129/500000000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2994018028410064390637691320998961872770463638917078153910288014302529090807203835527231069738027800444123526331516710869228430295386037351445810100307325410471962086101969911610542419028139377094353837872933740396425386599425077007347502966042753 (-5426419512024227583951321/1525301000000000000000000:ℚ) true))

private theorem localReplay461_packedTree1OK : localReplay461_packedTree1.check localReplay461_model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 false true)=true := by
  decide +kernel

private def localReplay461_packedTree2 : ScopedClippedTree 32 7 :=
  .split 0 false localReplay461_packedTree0 localReplay461_packedTree1

private theorem localReplay461_packedTree2OK : localReplay461_packedTree2.check localReplay461_model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay461_packedTree0OK,localReplay461_packedTree1OK⟩

private theorem localReplay461_tree_checked : localReplay461_tree.check localReplay461_model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false)=true := by
  rw [show localReplay461_tree=localReplay461_packedTree2 from rfl]
  exact localReplay461_packedTree2OK

private theorem localReplay461_scoped_sound_of_rows {n ns nc : ℕ} {M : ClippedChartReplay n ns nc 0}
    {p : ℝ} {a : ℚ} {X : Matrix3} (base : ClippedRowsHold M p a X) {R : RatioRanges}
    (hR : R.Contains X M.core.orders M.core.signs) (localReplay461_tree : ScopedClippedTree ns nc)
    (banks : localReplay461_tree.BanksSound M p X R) (checking : localReplay461_tree.check M R=true) : False := by
  induction localReplay461_tree generalizing R with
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

private theorem localReplay461_numeric300Collision251ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTbiGrouped4Support16 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay461_model.core.parameters p X localReplay461_model.core.orders localReplay461_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay461_model.core.signs i (localReplay461_model.core.orders i 0))
    (bank : localReplay461_tree.BanksSound localReplay461_model p X (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false))
    (ranges : (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).Contains X localReplay461_model.core.orders localReplay461_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(3 : ℝ) by norm_num).trans_le hL
  have hCore : ClippedRowsHold localReplay461_model p (3:ℚ) X := by
    refine ⟨chart,by norm_num,(by simpa using hL),localReplay461_cap_checked,mainPos,fun j => Fin.elim0 j,?_,?_⟩
    · simp only [localReplay461_model,asRow,Row.eval]
      simp
    · intro j
      apply lpSupportRow_of_norm_support
      intro x
      have h := localReplay461_support_checked j
      have power (i : Fin 3) :
          (localReplay461_directCoeff j i).natAbs^31 * (100000000:ℕ)^21 ≤
            (localReplay461_directUpper j i)^21 * (100000000:ℕ)^31 := by
        have H := Nat.mul_le_mul_right ((100000000:ℕ)^21) (h.1 i).2
        convert H using 1
        rw [show (31:ℕ)=10+21 from rfl,pow_add]
        ac_rfl
      have bound := integer_support_interval (b := (31/10:ℝ)) (m := 31) (n := 21) (D := 100000000)
        (by norm_num) (by norm_num) pPositive (by norm_num) hU (by norm_num)
        (localReplay461_directCoeff j) (localReplay461_directUpper j) (fun i => (h.1 i).1) power h.2 x
      change (∑ i : Fin 3, (((localReplay461_directCoeff j i : ℚ)/100000000 : ℚ) : ℝ)*x i) ≤ lpNorm p x
      norm_num only [Nat.cast_ofNat] at bound
      simpa only [Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat] using bound
  exact localReplay461_scoped_sound_of_rows hCore ranges localReplay461_tree bank localReplay461_tree_checked

theorem exclude300Collision251ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTbiGrouped4Support16 {p : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
    (ordered : OrderedChart p (localReplay461_model.core.parameters.k:ℝ) (localReplay461_model.core.parameters.A:ℝ)
      (localReplay461_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay461_model.core.orders localReplay461_model.core.signs)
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
    (region : (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).Contains (pairOrbitRow P) localReplay461_model.core.orders localReplay461_model.core.signs) : False := by
  have hA : (localReplay461_model.core.parameters.A:ℝ)<3 := by
    change (((2525301/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<localReplay461_model.core.parameters.k := by
    change (1:ℝ)<(((27331/25000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<localReplay461_model.core.parameters.d := by
    change (0:ℝ)<(((693361/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay461_model.core.parameters.firstTail:ℝ)=(251984209979/200000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)=(251984209979/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay461_model.core.parameters.firstTail:ℝ)+(localReplay461_model.core.parameters.secondTail:ℝ)=(576899828123/400000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)+(((14586281633/80000000000:ℚ):ℚ):ℝ)=(576899828123/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (3 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(251984209979/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(3:ℚ)) ⟨251984209979, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(576899828123/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(3:ℚ)) ⟨576899828123, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay461_model.core.signs i (localReplay461_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply localReplay461_numeric300Collision251ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTbiGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
  · constructor
    · intro region
      intro j
      let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
      change rowOk _
      fin_cases j
      · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
        have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 := by
          congr 1
          funext i
          fin_cases i <;> decide +kernel
        rw [h]
        exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 (pairFloor2 0)
    · intro region
      intro j
      let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
      change rowOk _
      fin_cases j
      · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-259498277/305060200:ℚ),(45561923/305060200:ℚ),(45561923/305060200:ℚ),(-1/10:ℚ),(0:ℚ),(0:ℚ),(-46699/15253010:ℚ)]) (0:ℚ))
        have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-259498277/305060200:ℚ),(45561923/305060200:ℚ),(45561923/305060200:ℚ),(-1/10:ℚ),(0:ℚ),(0:ℚ),(-46699/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (45561923/305060200:ℚ) (46699/15253010:ℚ) (1/10:ℚ) 0 := by
          congr 1
          funext i
          fin_cases i <;> decide +kernel
        rw [h]
        exact stationaryPairDeficitRule.sound (45561923/305060200:ℚ) (46699/15253010:ℚ) (1/10:ℚ) 0 (pairFloor0 0)
      · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6677576189/7626505000:ℚ),(948928811/7626505000:ℚ),(948928811/7626505000:ℚ),(-1/5:ℚ),(0:ℚ),(0:ℚ),(1016801/7626505:ℚ)]) (0:ℚ))
        have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6677576189/7626505000:ℚ),(948928811/7626505000:ℚ),(948928811/7626505000:ℚ),(-1/5:ℚ),(0:ℚ),(0:ℚ),(1016801/7626505:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (948928811/7626505000:ℚ) (-1016801/7626505:ℚ) (1/5:ℚ) 0 := by
          congr 1
          funext i
          fin_cases i <;> decide +kernel
        rw [h]
        exact stationaryPairDeficitRule.sound (948928811/7626505000:ℚ) (-1016801/7626505:ℚ) (1/5:ℚ) 0 (pairFloor1 0)
  · constructor
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 (pairFloor2 0)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 (pairFloor2 0)
    · intro region
      intro j
      let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
      change rowOk _
      fin_cases j
      · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
        have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 := by
          congr 1
          funext i
          fin_cases i <;> decide +kernel
        rw [h]
        exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 (pairFloor2 0)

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

private def localReplay462_supportWords : Array ℕ := #[867445113159404646353152107888240994739948020710428892294716046696143921767863324158359117397912765980968519135985885452045148172738538200232149074335489780466507521589352402064542000960116930996361031506314643409303514249593811994382510721486776175171888970665153702476583534478819900122348831403870316937508546278995309611448606427826715314582236063030045528942103540231997417675709906552337516112895768719462915,
  658543115634253170824598472575650304399424526640084472667458709597481067293346304681735595309291049542260450400541827594336065391277822659975742737191140470825310078511555676744378261699781682780874242083896051742063999342496077256885753074126438692995443902605745127540836720864118430112520958235508895718661631293982602492803881326012171005264363886200030089553623575071283922743477138421233870830785835686834074,
  730112358049251077113954511731602303385934044929593978316718787096873885561041145459647659131670043044847264243642348675348514182220733434749681741477852767140840615037176420887912951144346313612987766229305989530231316034190465352675177504583202053475464313749434316808599030917101081953305397520864129127656597592019667723643985267781825286937539871053140359819567108555182628228866668029754504306037362147729741,
  683692967463556578164858496719869669422108418815941286419342811094825630768791163714776308035466063885353750867403151838954132537349687827677964532656355200736786642748041938480760748558784719600983260098861320465742149504601158744896804488905549664669835721344609832019594246809034594522252822633408330019031193301737469984683335775168716407436839594707907939872734448127278751300986438212701653371766633556439330,
  786158742341890114984245006732527320145761372455076786797454719334015488508321191885421348439183524762232344270992478592652684956500437631900094954328408098531299568783302115412300807303108013062240446818603447873458254456845074061458627228986205216860002786807445281153409747982011249200974431583912232905053786324411247173521582541337053482715635216766987559400087648930822134040505910770559130608107098223968208,
  771543857475635615695381863234734979293736754362808543315537176598910847044251478449428628030463733846575082580337725872207721463897751566388292083517404066950252870387974445686813963249244257458294494697202550069280824894656633287032364123598955849572829147918985340054753746290291072965296699312517644653237592533013636960422864376235683735533385329832036818521565640213366152997761714621115904085022277992129144,
  569252329642361253388423192066291039132783456281462551649122383057767532555925585937539749787302847445167626864979714419619874680336138633899172111643898659868362212803072485946909134785329025294539424458587932142263827152972066324916123083588584183616200226799905190157363163228789067628972567420973778060274847536249378772722410184278161767026710573517970117947915933827892625373247578847894667611346068174836049,
  407631294017682411744696921339298594420648310114517221805510504200128219519634283341981453126596451926520479583788143151220409836020675031058718424837528698146779849533507377975770717270503651492792746552577640392670595318902797538569548776874191175001386105834455509964419827649860844770582881330315449057137108106241479417178849570679104245097683343608672207327654223485224321931141996219914500550898029497874716,
  1727729511405924766606989868769059410799269423630159946540544910358293152845577814444175259870326523384743307072572906661611897582766130726460993282120239666258338723017099175725572]

private def localReplay462_model : ClippedChartReplay 64 135 27 0 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![0,2,1],![1,2,0]],![![true,true,true],![true,false,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (31/21:ℚ) localReplay462_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(1/2:ℚ),(5/8:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2273942390609/2500000000000:ℚ),(331909199751/1250000000000:ℚ),(348767088721/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7121851197247/10000000000000:ℚ),(1639283959007/2500000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2050406932893/2500000000000:ℚ),(2198791383689/5000000000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(5/8:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2076906325299/2500000000000:ℚ),(489538051999/1250000000000:ℚ),(348767088721/5000000000000:ℚ)⟩⟩,⟨⟨(5/8:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4239187187457/5000000000000:ℚ),(230539936523/625000000000:ℚ),(40038613721/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(526921343293/625000000000:ℚ),(2084234503131/5000000000000:ℚ),(128598727171/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7121851197247/10000000000000:ℚ),(2084234503131/5000000000000:ℚ),(1566087749783/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7792179692861/10000000000000:ℚ),(792989072797/2500000000000:ℚ),(697007805853/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6125338482173/10000000000000:ℚ),(645622715167/1250000000000:ℚ),(1566087749783/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7792179692861/10000000000000:ℚ),(1630149639/3125000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8711550119403/10000000000000:ℚ),(844434497929/2500000000000:ℚ),(1017316715621/7500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5781194206019/10000000000000:ℚ),(5463659407171/7500000000000:ℚ),(1017316715621/7500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(718178295591/1000000000000:ℚ),(1058091317/1953125000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3717114388807/5000000000000:ℚ),(645622715167/1250000000000:ℚ),(128598727171/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(718178295591/1000000000000:ℚ),(1058091317/1953125000:ℚ),(40038613721/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(5781194206019/10000000000000:ℚ),(1463317568411/2500000000000:ℚ),(697007805853/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2599210498949/10000000000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8865886394799/10000000000000:ℚ),(792989072797/2500000000000:ℚ),(40038613721/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(7/8:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3322199354149/5000000000000:ℚ),(587791367159/1250000000000:ℚ),(697007805853/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(7/8:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7192192820069/10000000000000:ℚ),(26346267737/62500000000:ℚ),(318070896717/1250000000000:ℚ)⟩⟩,⟨⟨(7/8:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3294927727327/5000000000000:ℚ),(160029425953/312500000000:ℚ),(572805434071/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3521312425471/5000000000000:ℚ),(145880382319/312500000000:ℚ),(572805434071/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5781194206019/10000000000000:ℚ),(145880382319/312500000000:ℚ),(15520036183/39062500000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(7/8:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3764912803551/5000000000000:ℚ),(154792833587/312500000000:ℚ),(282364698057/1750000000000:ℚ)⟩⟩,⟨⟨(7/8:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5249317581059/10000000000000:ℚ),(6614707366479/8750000000000:ℚ),(282364698057/1750000000000:ℚ)⟩⟩,⟨⟨(7/8:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3358863043827/5000000000000:ℚ),(183796387853/312500000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(2441406250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(2441406250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩],![⟨(6699218750001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(6699218750001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(6699218750001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(6699218750001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def localReplay462_tree : ScopedClippedTree 135 27 :=
  .split 0 false
  (.split 1 false
  (.split 0 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1414512860939360658973893765171545342758792512239518422810962699053304918929813982708668400522386769087733030977859780479118336292031364780270914354628282517518764826480089121244618854120296163766402690647401722627008014944619955568461577435005184 (-271327441752396275632825383/76265050000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1644457020480329272295862268109786530925108925536538550662809397605320664173337293774019883141697621551665150501956969772388067579982410569307268381682368553580634053021193007111090279082026963792991384356508379890922881918378551453859274014630148 (-70078218960188844305372757/20069750000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1933810062986492618529310081876837337783407335924702114244421229654448133271315055524846980863602013221537566891581873536020255794291839940434074619250821439403925122823795640241673409868493363479756740325299001119788735899539983004924042276577541 (-2709177526325615802658066431/762650500000000000000000000:ℚ) true))))
  (.split 2 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2194756712835303073346616019841246472055263799149008346937299331578799239033168417268002279758407850220647004168398552217011149846301055879296890416365191400154823942157525392852289700905398350411961392291270439600588523193861738029941435544817928 (-1758383253179566372113/500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2416949045128736069748184783555224107500743251663668154799621087958885654808051233594721805902869870013201315004658806781386360516423729262733528302252944668940002908115643577410693835711924007670193289281126616565664315228902682311159525116428552 (-20924624297813713233514443/5958207031250000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2382821548181834589500825004949150074673812549551508474214987563704979801905944909060243594847586831053690943888728548096252084075874017841091803023548343652267378875792722765533713494868575788984593342476878158561951913010879171487260191551996168 (-2708121913197361099235709243/762650500000000000000000000:ℚ) true)))))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6677576189/7626505000:ℚ),(948928811/7626505000:ℚ),(948928811/7626505000:ℚ),(-1/5:ℚ),(0:ℚ),(0:ℚ),(1016801/7626505:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 3079670601273328589815527883278001326468169995639462079647294694358885722480320827407885477783461478917685442417835182913603262597556955029729060557444772993905337007210609324533345001134988703600024849483564917184395983060306059914814244229570826 (-541033963899183640560490257/152530100000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6677576189/7626505000:ℚ),(948928811/7626505000:ℚ),(948928811/7626505000:ℚ),(-1/5:ℚ),(0:ℚ),(0:ℚ),(1016801/7626505:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 3023610650416253700092965370415482305869569687786878129737565284219131707378758920255937615225717397238488579631504643032462374508169691498032549553678877693327801601529871880397644456834685519672440683084943789911347208529971441764903566354796810 (-2705949368596855258211073001/762650500000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 2 false
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2615412101997784652178288470927049973416984045266517786230816024715069992232794835813542532963864307692015612183703359953950841364568967488171902111087608178803837941206430907425916632006819852499041874553638755377282445673524727034963662488227969 (-107645633293664125681199799/30506020000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2452064788699066133078446080846726142823821866917460137763368056785569885900155586175855778092014667918227691247815788705047372409698931727646062474778974594956170278392379110215920119751766932311564250453493944515774913689515846895220231123538191 (-1765572114226931356371/500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2840910701525739170889037767852116739689555507478971910222444819049827263940711343526596087890963862191408460381305725574024874022500896904364512190630582057220385629374806412149101314625625141095923608492682527786275749937899258944686443284521230 (-542634523871503725166102173/152530100000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3029372440012615070157251654860568438396951530366006295626357692588721726803781470468221266427413233775947851239130779769710132222240378547620965301194246598641050247913768416653907532774568307229564199746351260317793527896943353458546464489156737 (-13304940560478455965438077/3813252500000000000000000:ℚ) true))))
  (.split 2 false
  (.split 2 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2040530149309646466906659360101462896950008907888655454874033452346934329105242589813239038143828239263885503624041988106304275207833251313764577799435708931243912390905153777638042905758425360568491502495265059077495781496218456113458788655304976 (-2698117285342538592899615499/762650500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3014340808007981860159351582799788119515774299948285880633009151774776947254182872479939168122707971875739320011452849304278303551607446469689090586241330048163845578390511836650280098393461192547272220186467272899314657063675034249816406469304449 (-1357300170167032031688542931/381325250000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1842757987295410680683347776118649399972420147945812213214351124149285371940023185064408779719196302367327764602282571896295777312562064464380916885467731931021426708547938269117208406892572011970923039434756309402187998687822337861468354741796993 (-2708020969363825476625593477/762650500000000000000000000:ℚ) true))))
  (.split 2 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1613904230442736779523590428299690328288064218699291306949665771796145174092877464154498512588356773335942450367953528677238242810338039714274862626128175083555337752134366494152359376321757164678913410600341720577595824377630629023230095979471113 (-1352619330925593758136300099/381325250000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2981738697503396657622871253841976165950363228350988954073933583619964687390882028123643616861376882323641272737382643255469651795685339132856189144685839044528086067031053094259272841992026104005911613526653761491800511724222579150133028553453843 (-338363771409884375375291397/95331312500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2915346345719398404999942373016793599314445893178247270084665890397961653406974829289804781475201935137127474092967763505789501803864636836919486564573407854126620911752235681063005361314164782530601580286395038899672479076822227802685215469957249 (-1354901807018402927851984221/381325250000000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2074663767285421028692757950132702048622163751880590959925344348790339261253456544721340818684235201921763611943840391935657785056793563389141053678160679575948124809774632131401802037159189031513870598696674418107645261431556880189495368763195521 (-671652548055857688419198481/190662625000000000000000000:ℚ) true)))
  (.split 2 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1619302847674888168398278992677429468356361477954408422689718180691320284030779836969871178563912008772508266573610347228619808663510218359690279174678066999417814967343110681340165468119710779968476846808503266814297396272499745573752773727768705 (-678459150373905263823599433/190662625000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 947161366703421372725077508471444343977036794727565855478649871518630566771328008340249196580521106387198773457768443378879010491790199804122040554307164828712631867563328810464939837522463205677248111199159087522943910331637300979049781764182295 (-2714450776380259445917880637/762650500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 885852854985866307288895114237274175542863966109929630380943091578873113463558764923423237072458548953919834255226499820491118101245757041367494335550610630370914406520921715954479378030125738105601568572848101102605824002907975036272817571487873 (-169559344622557334456369949/47665656250000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1036164147974442397254455210058902289933299099066659919622652368931104066818902454368236590035432867779925457139472791005263775225811016126885586095714050927781646845939737596845988998768655422014121277483648262533257016406902252746028963254829335 (-662573534848021239622947/186193969726562500000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1207741119476835047033929395273952511391376058367556536534625909829740369261301055175451611764607576121160100110876609437156587445973112559015405538299039984271559300173782385207787007429483010977227044204633018854320806476290052956986785650938135 (-1357058205479700597667329939/381325250000000000000000000:ℚ) true))))))))))

private theorem localReplay462_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay462_model.capPower j) (localReplay462_model.caps j) (3:ℚ) := by
  decide +kernel

private def localReplay462_directCaps : Array ℕ := #[72238351863174827812106, 540472063058004104061826, 28278536053183865857158, 51959057641214244267154, 535011765071009454877763, 483234338380502854768169, 62582434755492215560473, 481567574313908734588189, 57003249435819473461592, 292120632407831048012297, 21278915321926220169801, 67816896592199961462342, 561724704140909937569888, 59527555814387345891145, 76923628037161139509863, 486405953092979550438509, 73324276480096435865060, 70317873964169241560586, 74694544268313777778728, 227808322138563131887915, 811571068810584797939224, 79157630124624383077494, 568269216505483998624947, 2320347202874684211348, 10615542957711371490218, 192518077983109963360915, 237032863902656703228333, 10087396927871942116103, 34890989993577063053955, 12570555570025095500336, 262322088988270030361623, 36969293776308597183907, 600996405321013155712882, 226054637114033021950433, 24170568484723925479812, 154632319336965257292764, 1442041794279452185879229, 573862309107801770014008, 47039327052858750719916, 746122904256437458652728, 557759375619760447661313, 353463143840060726061731, 666585749482759163233591, 79163863329826157823928, 712607781873400459380287, 434432406590734189776615, 369635659959733392167432, 153262182870990253663562, 111093660700870465537872, 502755598531590961766939, 319244244934997578611647, 51013358264895803750666, 320089390414577494017925, 538386608798860159211295, 304320224412465242565753, 38924309898011484232574, 261645771669223603958585, 803089992032550088709017, 815745611388630050462475, 542634998134360373937998, 90107484522395424728945, 520020515101894952426135, 522210427293984921697796, 71910257902302650978120, 674483904039056752393475, 83344573088943261846277, 10270333809387150248822, 21149174861807305195801, 235289523362959840668518, 76861138901920808916320, 487252937078981985178772, 643736450605738562231273, 127196539846865726329150, 278494718031672436247136, 453111130930340215530662, 271174817128340265836620, 1819653894504574571207, 463745947832348710128672, 5425180494701649905042, 274546427989103741467509, 798309667103446114429, 469207733280687379266633, 3275161985274502314238, 601219838687578074954782, 569727013533333404392890, 494811454268504276109676, 229918188291208499011245, 78173572575401177262621, 70441216852311343956674, 325270813102437444983763, 308177309940217106411339, 912421220676001209534152, 127923036287433482060289, 723797748679671143424418, 284246135047562119411408, 240775082766183101371943, 606698575018793466585923, 45875016884531275693618, 67397016963397392685627, 348839946109117486483062, 292229792738454567509836, 161477015002250123986245, 576888222794474091504501, 102593494726536737895834, 268084856483637626675132, 79266289809544163908997, 712176336035326424424030, 456751742179830842178344, 5029198657221308110, 387041212415196152897085, 74930229032877880895472, 38157001868610632035751, 5155956977747914737752, 12036646525851344790247, 676810433160619237413355, 659669390919914963054579, 387276083515922522944661, 655408373118054847916640, 398101151764528647060291, 126582622275250939079949, 247221319769990924498330, 708217816090169387030577, 401990064380017827283389, 224258672100102884636407, 716224621715756916276445, 397904615006288544395319, 394655231877891992132258, 360895668967534106498962, 1104003297486403029518637, 335319348166603218479840, 389391802963346565787126, 350221705057483939628419, 388304453910973268270415, 726669874274280528973536, 1110532237920335136826922]

private def localReplay462_directCoeff (j : Fin 135) (i : Fin 3) : ℤ :=
  let code := localReplay462_supportWords[j.val/16]! >>> (86*(j.val%16))
  (((code >>> (2+28*i.val)) % (2^28)):ℤ)-100000000

private def localReplay462_directUpper (j : Fin 135) (i : Fin 3) : ℕ :=
  (localReplay462_directCaps[j.val]! >>> (27*i.val)) % (2^27)

private abbrev localReplay462_directValid (j : Fin 135) : Prop :=
  (∀ i : Fin 3, (localReplay462_directCoeff j i).natAbs≤100000000 ∧
    (localReplay462_directCoeff j i).natAbs^31≤(100000000:ℕ)^10*(localReplay462_directUpper j i)^21) ∧
  localReplay462_directUpper j 0 + localReplay462_directUpper j 1 + localReplay462_directUpper j 2≤100000000

private def localReplay462_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤135) (j : Fin n) :
    Fin 135 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay462_supportThrough32 : ∀ j : Fin 32,localReplay462_directValid (localReplay462_supportIndex 0 (by decide) j) := by
  decide +kernel

private theorem localReplay462_supportThrough64 : ∀ j : Fin 32,localReplay462_directValid (localReplay462_supportIndex 32 (by decide) j) := by
  decide +kernel

private theorem localReplay462_supportThrough96 : ∀ j : Fin 32,localReplay462_directValid (localReplay462_supportIndex 64 (by decide) j) := by
  decide +kernel

private theorem localReplay462_supportThrough128 : ∀ j : Fin 32,localReplay462_directValid (localReplay462_supportIndex 96 (by decide) j) := by
  decide +kernel

private theorem localReplay462_supportThrough135 : ∀ j : Fin 7,localReplay462_directValid (localReplay462_supportIndex 128 (by decide) j) := by
  decide +kernel

private theorem localReplay462_support_checked : ∀ j,localReplay462_directValid j := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay462_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay462_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h64 : j.val<64
  · let offset : Fin 32 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay462_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay462_supportThrough64 offset
    rwa [atIndex] at valid
  by_cases h96 : j.val<96
  · let offset : Fin 32 := ⟨j.val-64,by omega⟩
    have atIndex : localReplay462_supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := localReplay462_supportThrough96 offset
    rwa [atIndex] at valid
  by_cases h128 : j.val<128
  · let offset : Fin 32 := ⟨j.val-96,by omega⟩
    have atIndex : localReplay462_supportIndex 96 (by decide) offset=j := by
      apply Fin.ext
      change 96+(j.val-96)=j.val
      omega
    have valid := localReplay462_supportThrough128 offset
    rwa [atIndex] at valid
  by_cases h135 : j.val<135
  · let offset : Fin 7 := ⟨j.val-128,by omega⟩
    have atIndex : localReplay462_supportIndex 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := localReplay462_supportThrough135 offset
    rwa [atIndex] at valid
  omega

private def localReplay462_packedTree0 : ScopedClippedTree 135 27 :=
  .split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1414512860939360658973893765171545342758792512239518422810962699053304918929813982708668400522386769087733030977859780479118336292031364780270914354628282517518764826480089121244618854120296163766402690647401722627008014944619955568461577435005184 (-271327441752396275632825383/76265050000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1644457020480329272295862268109786530925108925536538550662809397605320664173337293774019883141697621551665150501956969772388067579982410569307268381682368553580634053021193007111090279082026963792991384356508379890922881918378551453859274014630148 (-70078218960188844305372757/20069750000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1933810062986492618529310081876837337783407335924702114244421229654448133271315055524846980863602013221537566891581873536020255794291839940434074619250821439403925122823795640241673409868493363479756740325299001119788735899539983004924042276577541 (-2709177526325615802658066431/762650500000000000000000000:ℚ) true)))

private theorem localReplay462_packedTree0OK : localReplay462_packedTree0.check localReplay462_model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 false false).bisect 1 false false).bisect 0 true false)=true := by
  decide +kernel

private def localReplay462_packedTree1 : ScopedClippedTree 135 27 :=
  .split 2 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2194756712835303073346616019841246472055263799149008346937299331578799239033168417268002279758407850220647004168398552217011149846301055879296890416365191400154823942157525392852289700905398350411961392291270439600588523193861738029941435544817928 (-1758383253179566372113/500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2416949045128736069748184783555224107500743251663668154799621087958885654808051233594721805902869870013201315004658806781386360516423729262733528302252944668940002908115643577410693835711924007670193289281126616565664315228902682311159525116428552 (-20924624297813713233514443/5958207031250000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2382821548181834589500825004949150074673812549551508474214987563704979801905944909060243594847586831053690943888728548096252084075874017841091803023548343652267378875792722765533713494868575788984593342476878158561951913010879171487260191551996168 (-2708121913197361099235709243/762650500000000000000000000:ℚ) true)))

private theorem localReplay462_packedTree1OK : localReplay462_packedTree1.check localReplay462_model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 false false).bisect 1 false false).bisect 0 true true)=true := by
  decide +kernel

private def localReplay462_packedTree2 : ScopedClippedTree 135 27 :=
  .split 0 true localReplay462_packedTree0 localReplay462_packedTree1

private theorem localReplay462_packedTree2OK : localReplay462_packedTree2.check localReplay462_model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay462_packedTree0OK,localReplay462_packedTree1OK⟩

private def localReplay462_packedTree3 : ScopedClippedTree 135 27 :=
  .split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6677576189/7626505000:ℚ),(948928811/7626505000:ℚ),(948928811/7626505000:ℚ),(-1/5:ℚ),(0:ℚ),(0:ℚ),(1016801/7626505:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 3079670601273328589815527883278001326468169995639462079647294694358885722480320827407885477783461478917685442417835182913603262597556955029729060557444772993905337007210609324533345001134988703600024849483564917184395983060306059914814244229570826 (-541033963899183640560490257/152530100000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6677576189/7626505000:ℚ),(948928811/7626505000:ℚ),(948928811/7626505000:ℚ),(-1/5:ℚ),(0:ℚ),(0:ℚ),(1016801/7626505:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 3023610650416253700092965370415482305869569687786878129737565284219131707378758920255937615225717397238488579631504643032462374508169691498032549553678877693327801601529871880397644456834685519672440683084943789911347208529971441764903566354796810 (-2705949368596855258211073001/762650500000000000000000000:ℚ) true))

private theorem localReplay462_packedTree3OK : localReplay462_packedTree3.check localReplay462_model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private def localReplay462_packedTree4 : ScopedClippedTree 135 27 :=
  .split 1 false localReplay462_packedTree2 localReplay462_packedTree3

private theorem localReplay462_packedTree4OK : localReplay462_packedTree4.check localReplay462_model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay462_packedTree2OK,localReplay462_packedTree3OK⟩

private def localReplay462_packedTree5 : ScopedClippedTree 135 27 :=
  .split 2 false
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2615412101997784652178288470927049973416984045266517786230816024715069992232794835813542532963864307692015612183703359953950841364568967488171902111087608178803837941206430907425916632006819852499041874553638755377282445673524727034963662488227969 (-107645633293664125681199799/30506020000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2452064788699066133078446080846726142823821866917460137763368056785569885900155586175855778092014667918227691247815788705047372409698931727646062474778974594956170278392379110215920119751766932311564250453493944515774913689515846895220231123538191 (-1765572114226931356371/500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2840910701525739170889037767852116739689555507478971910222444819049827263940711343526596087890963862191408460381305725574024874022500896904364512190630582057220385629374806412149101314625625141095923608492682527786275749937899258944686443284521230 (-542634523871503725166102173/152530100000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3029372440012615070157251654860568438396951530366006295626357692588721726803781470468221266427413233775947851239130779769710132222240378547620965301194246598641050247913768416653907532774568307229564199746351260317793527896943353458546464489156737 (-13304940560478455965438077/3813252500000000000000000:ℚ) true)))

private theorem localReplay462_packedTree5OK : localReplay462_packedTree5.check localReplay462_model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false)=true := by
  decide +kernel

private def localReplay462_packedTree6 : ScopedClippedTree 135 27 :=
  .split 2 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2040530149309646466906659360101462896950008907888655454874033452346934329105242589813239038143828239263885503624041988106304275207833251313764577799435708931243912390905153777638042905758425360568491502495265059077495781496218456113458788655304976 (-2698117285342538592899615499/762650500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3014340808007981860159351582799788119515774299948285880633009151774776947254182872479939168122707971875739320011452849304278303551607446469689090586241330048163845578390511836650280098393461192547272220186467272899314657063675034249816406469304449 (-1357300170167032031688542931/381325250000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1842757987295410680683347776118649399972420147945812213214351124149285371940023185064408779719196302367327764602282571896295777312562064464380916885467731931021426708547938269117208406892572011970923039434756309402187998687822337861468354741796993 (-2708020969363825476625593477/762650500000000000000000000:ℚ) true)))

private theorem localReplay462_packedTree6OK : localReplay462_packedTree6.check localReplay462_model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 false false)=true := by
  decide +kernel

private def localReplay462_packedTree7 : ScopedClippedTree 135 27 :=
  .leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1613904230442736779523590428299690328288064218699291306949665771796145174092877464154498512588356773335942450367953528677238242810338039714274862626128175083555337752134366494152359376321757164678913410600341720577595824377630629023230095979471113 (-1352619330925593758136300099/381325250000000000000000000:ℚ) true)

private theorem localReplay462_packedTree7OK : localReplay462_packedTree7.check localReplay462_model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 false true).bisect 2 true false)=true := by
  decide +kernel

private def localReplay462_packedTree8 : ScopedClippedTree 135 27 :=
  .split 1 false
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2981738697503396657622871253841976165950363228350988954073933583619964687390882028123643616861376882323641272737382643255469651795685339132856189144685839044528086067031053094259272841992026104005911613526653761491800511724222579150133028553453843 (-338363771409884375375291397/95331312500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2915346345719398404999942373016793599314445893178247270084665890397961653406974829289804781475201935137127474092967763505789501803864636836919486564573407854126620911752235681063005361314164782530601580286395038899672479076822227802685215469957249 (-1354901807018402927851984221/381325250000000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2074663767285421028692757950132702048622163751880590959925344348790339261253456544721340818684235201921763611943840391935657785056793563389141053678160679575948124809774632131401802037159189031513870598696674418107645261431556880189495368763195521 (-671652548055857688419198481/190662625000000000000000000:ℚ) true))

private theorem localReplay462_packedTree8OK : localReplay462_packedTree8.check localReplay462_model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 false true).bisect 2 true true).bisect 0 true false)=true := by
  decide +kernel

private def localReplay462_packedTree9 : ScopedClippedTree 135 27 :=
  .leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1619302847674888168398278992677429468356361477954408422689718180691320284030779836969871178563912008772508266573610347228619808663510218359690279174678066999417814967343110681340165468119710779968476846808503266814297396272499745573752773727768705 (-678459150373905263823599433/190662625000000000000000000:ℚ) true)

private theorem localReplay462_packedTree9OK : localReplay462_packedTree9.check localReplay462_model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 2 true false)=true := by
  decide +kernel

private def localReplay462_packedTree10 : ScopedClippedTree 135 27 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 947161366703421372725077508471444343977036794727565855478649871518630566771328008340249196580521106387198773457768443378879010491790199804122040554307164828712631867563328810464939837522463205677248111199159087522943910331637300979049781764182295 (-2714450776380259445917880637/762650500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 885852854985866307288895114237274175542863966109929630380943091578873113463558764923423237072458548953919834255226499820491118101245757041367494335550610630370914406520921715954479378030125738105601568572848101102605824002907975036272817571487873 (-169559344622557334456369949/47665656250000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1036164147974442397254455210058902289933299099066659919622652368931104066818902454368236590035432867779925457139472791005263775225811016126885586095714050927781646845939737596845988998768655422014121277483648262533257016406902252746028963254829335 (-662573534848021239622947/186193969726562500000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1207741119476835047033929395273952511391376058367556536534625909829740369261301055175451611764607576121160100110876609437156587445973112559015405538299039984271559300173782385207787007429483010977227044204633018854320806476290052956986785650938135 (-1357058205479700597667329939/381325250000000000000000000:ℚ) true))))

private theorem localReplay462_packedTree10OK : localReplay462_packedTree10.check localReplay462_model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def localReplay462_packedTree11 : ScopedClippedTree 135 27 :=
  .split 2 true localReplay462_packedTree9 localReplay462_packedTree10

private theorem localReplay462_packedTree11OK : localReplay462_packedTree11.check localReplay462_model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 false true).bisect 2 true true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay462_packedTree9OK,localReplay462_packedTree10OK⟩

private def localReplay462_packedTree12 : ScopedClippedTree 135 27 :=
  .split 0 true localReplay462_packedTree8 localReplay462_packedTree11

private theorem localReplay462_packedTree12OK : localReplay462_packedTree12.check localReplay462_model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay462_packedTree8OK,localReplay462_packedTree11OK⟩

private def localReplay462_packedTree13 : ScopedClippedTree 135 27 :=
  .split 2 true localReplay462_packedTree7 localReplay462_packedTree12

private theorem localReplay462_packedTree13OK : localReplay462_packedTree13.check localReplay462_model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay462_packedTree7OK,localReplay462_packedTree12OK⟩

private def localReplay462_packedTree14 : ScopedClippedTree 135 27 :=
  .split 2 false localReplay462_packedTree6 localReplay462_packedTree13

private theorem localReplay462_packedTree14OK : localReplay462_packedTree14.check localReplay462_model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay462_packedTree6OK,localReplay462_packedTree13OK⟩

private def localReplay462_packedTree15 : ScopedClippedTree 135 27 :=
  .split 0 true localReplay462_packedTree5 localReplay462_packedTree14

private theorem localReplay462_packedTree15OK : localReplay462_packedTree15.check localReplay462_model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay462_packedTree5OK,localReplay462_packedTree14OK⟩

private def localReplay462_packedTree16 : ScopedClippedTree 135 27 :=
  .split 0 false localReplay462_packedTree4 localReplay462_packedTree15

private theorem localReplay462_packedTree16OK : localReplay462_packedTree16.check localReplay462_model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay462_packedTree4OK,localReplay462_packedTree15OK⟩

private theorem localReplay462_tree_checked : localReplay462_tree.check localReplay462_model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true)=true := by
  rw [show localReplay462_tree=localReplay462_packedTree16 from rfl]
  exact localReplay462_packedTree16OK

private theorem localReplay462_scoped_sound_of_rows {n ns nc : ℕ} {M : ClippedChartReplay n ns nc 0}
    {p : ℝ} {a : ℚ} {X : Matrix3} (base : ClippedRowsHold M p a X) {R : RatioRanges}
    (hR : R.Contains X M.core.orders M.core.signs) (localReplay462_tree : ScopedClippedTree ns nc)
    (banks : localReplay462_tree.BanksSound M p X R) (checking : localReplay462_tree.check M R=true) : False := by
  induction localReplay462_tree generalizing R with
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

private theorem localReplay462_numeric300Collision251ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTbjGrouped4Support16 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay462_model.core.parameters p X localReplay462_model.core.orders localReplay462_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay462_model.core.signs i (localReplay462_model.core.orders i 0))
    (bank : localReplay462_tree.BanksSound localReplay462_model p X (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true))
    (ranges : (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).Contains X localReplay462_model.core.orders localReplay462_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(3 : ℝ) by norm_num).trans_le hL
  have hCore : ClippedRowsHold localReplay462_model p (3:ℚ) X := by
    refine ⟨chart,by norm_num,(by simpa using hL),localReplay462_cap_checked,mainPos,fun j => Fin.elim0 j,?_,?_⟩
    · simp only [localReplay462_model,asRow,Row.eval]
      simp
    · intro j
      apply lpSupportRow_of_norm_support
      intro x
      have h := localReplay462_support_checked j
      have power (i : Fin 3) :
          (localReplay462_directCoeff j i).natAbs^31 * (100000000:ℕ)^21 ≤
            (localReplay462_directUpper j i)^21 * (100000000:ℕ)^31 := by
        have H := Nat.mul_le_mul_right ((100000000:ℕ)^21) (h.1 i).2
        convert H using 1
        rw [show (31:ℕ)=10+21 from rfl,pow_add]
        ac_rfl
      have bound := integer_support_interval (b := (31/10:ℝ)) (m := 31) (n := 21) (D := 100000000)
        (by norm_num) (by norm_num) pPositive (by norm_num) hU (by norm_num)
        (localReplay462_directCoeff j) (localReplay462_directUpper j) (fun i => (h.1 i).1) power h.2 x
      change (∑ i : Fin 3, (((localReplay462_directCoeff j i : ℚ)/100000000 : ℚ) : ℝ)*x i) ≤ lpNorm p x
      norm_num only [Nat.cast_ofNat] at bound
      simpa only [Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat] using bound
  exact localReplay462_scoped_sound_of_rows hCore ranges localReplay462_tree bank localReplay462_tree_checked

theorem exclude300Collision251ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTbjGrouped4Support16 {p : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
    (ordered : OrderedChart p (localReplay462_model.core.parameters.k:ℝ) (localReplay462_model.core.parameters.A:ℝ)
      (localReplay462_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay462_model.core.orders localReplay462_model.core.signs)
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
    (region : (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).Contains (pairOrbitRow P) localReplay462_model.core.orders localReplay462_model.core.signs) : False := by
  have hA : (localReplay462_model.core.parameters.A:ℝ)<3 := by
    change (((2525301/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<localReplay462_model.core.parameters.k := by
    change (1:ℝ)<(((27331/25000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<localReplay462_model.core.parameters.d := by
    change (0:ℝ)<(((693361/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay462_model.core.parameters.firstTail:ℝ)=(251984209979/200000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)=(251984209979/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay462_model.core.parameters.firstTail:ℝ)+(localReplay462_model.core.parameters.secondTail:ℝ)=(576899828123/400000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)+(((14586281633/80000000000:ℚ):ℚ):ℝ)=(576899828123/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (3 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(251984209979/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(3:ℚ)) ⟨251984209979, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(576899828123/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(3:ℚ)) ⟨576899828123, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay462_model.core.signs i (localReplay462_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply localReplay462_numeric300Collision251ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTbjGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
  · constructor
    · constructor
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 (pairFloor2 0)
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 (pairFloor2 0)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 (pairFloor2 0)
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 (pairFloor2 0)
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 (pairFloor2 0)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 (pairFloor2 0)
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6677576189/7626505000:ℚ),(948928811/7626505000:ℚ),(948928811/7626505000:ℚ),(-1/5:ℚ),(0:ℚ),(0:ℚ),(1016801/7626505:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6677576189/7626505000:ℚ),(948928811/7626505000:ℚ),(948928811/7626505000:ℚ),(-1/5:ℚ),(0:ℚ),(0:ℚ),(1016801/7626505:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (948928811/7626505000:ℚ) (-1016801/7626505:ℚ) (1/5:ℚ) 0 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact stationaryPairDeficitRule.sound (948928811/7626505000:ℚ) (-1016801/7626505:ℚ) (1/5:ℚ) 0 (pairFloor1 0)
        · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 (pairFloor2 0)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6677576189/7626505000:ℚ),(948928811/7626505000:ℚ),(948928811/7626505000:ℚ),(-1/5:ℚ),(0:ℚ),(0:ℚ),(1016801/7626505:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6677576189/7626505000:ℚ),(948928811/7626505000:ℚ),(948928811/7626505000:ℚ),(-1/5:ℚ),(0:ℚ),(0:ℚ),(1016801/7626505:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (948928811/7626505000:ℚ) (-1016801/7626505:ℚ) (1/5:ℚ) 0 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact stationaryPairDeficitRule.sound (948928811/7626505000:ℚ) (-1016801/7626505:ℚ) (1/5:ℚ) 0 (pairFloor1 0)
        · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 (pairFloor2 0)
  · constructor
    · constructor
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 (pairFloor2 0)
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 (pairFloor2 0)
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 (pairFloor2 0)
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 (pairFloor2 0)
    · constructor
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 (pairFloor2 0)
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 (pairFloor2 0)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 (pairFloor2 0)
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 (pairFloor2 0)
        · constructor
          · constructor
            · constructor
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 (pairFloor2 0)
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 (pairFloor2 0)
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 (pairFloor2 0)
          · constructor
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 (pairFloor2 0)
            · constructor
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 (pairFloor2 0)
              · constructor
                · intro region
                  intro j
                  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                  change rowOk _
                  fin_cases j
                  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
                    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 := by
                      congr 1
                      funext i
                      fin_cases i <;> decide +kernel
                    rw [h]
                    exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 (pairFloor2 0)
                · constructor
                  · intro region
                    intro j
                    let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                    change rowOk _
                    fin_cases j
                    · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
                      have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 := by
                        congr 1
                        funext i
                        fin_cases i <;> decide +kernel
                      rw [h]
                      exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 (pairFloor2 0)
                  · intro region
                    intro j
                    let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                    change rowOk _
                    fin_cases j
                    · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
                      have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 := by
                        congr 1
                        funext i
                        fin_cases i <;> decide +kernel
                      rw [h]
                      exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 (pairFloor2 0)

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000

theorem exclude300Collision251ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportCover {p : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
    (ordered : OrderedChart p (((27331/25000:ℚ):ℚ):ℝ) (((2525301/1000000:ℚ):ℚ):ℝ)
      (((693361/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,false,false],![true,true,true]])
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
    (region : (tailRatioRanges (1:ℚ)).Contains (pairOrbitRow P) ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,false,false],![true,true,true]]) : False := by
  rcases (tailRatioRanges (1:ℚ)).covers_bisection region 0 false with region | region
  · exact exclude300Collision251ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTaGrouped4Support16 P hL hU ordered floor pairFloor0 pairFloor1 pairFloor2 region
  · rcases ((tailRatioRanges (1:ℚ)).bisect 0 false true).covers_bisection region 2 false with region | region
    · exact exclude300Collision251ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTbiGrouped4Support16 P hL hU ordered floor pairFloor0 pairFloor1 pairFloor2 region
    · exact exclude300Collision251ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTbjGrouped4Support16 P hL hU ordered floor pairFloor0 pairFloor1 pairFloor2 region

end HlawkaSchatten.MiddlePrimal
end

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6
open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal.PortableBridgePair251

set_option autoImplicit false

def indices : Fin 1 → Fin 409 := ![251]

theorem exclude {p κ : ℝ} {P : PairSignMatrix} (i : Fin 1)
    (ha : 3 ≤ p) (hb : p ≤ (31/10 : ℝ))
    (state : GlobalPairFailure p (cyclicConstant p) κ P)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000) (pairOrbitRow P)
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
      (representativePattern (251 : Fin 409)).1 (representativePattern (251 : Fin 409)).2 at fixed
    change (tailRatioRanges (1 : ℚ)).Contains (pairOrbitRow P) (representativePattern (251 : Fin 409)).1 (representativePattern (251 : Fin 409)).2 at ranges
    have pattern : representativePattern (251 : Fin 409) = (![![0,1,2],![0,2,1],![1,2,0]], ![![true,true,true],![true,false,false],![true,true,true]]) := by decide +kernel
    rw [pattern] at fixed ranges
    exact exclude300Collision251ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportCover P ha hb
      (by simpa only [Rat.cast_div, Rat.cast_ofNat] using fixed) floor pairFloor0 pairFloor1 pairFloor2 ranges

end HlawkaSchatten.MiddlePrimal.PortableBridgePair251

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal

theorem solution (p : ℝ) (ha : 3 ≤ p) (hb : p ≤ 31/10) (j : Fin 1) :
    Lower300Adverse p ((![251] : Fin 1 → Fin 409) j) := by
  intro κ P _ state chart
  exact PortableBridgePair251.exclude j ha hb state chart

#print axioms solution
