-- Prove2me | solution 1 for Hlawka290.bridge_pair_46
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-05T19:19:39.025658+00:00
-- url     : https://prove2.me/submissions/fedf3e4a-69c7-489f-b3cf-92400f523c08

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

private def localReplay444_supportWords : Array ℕ := #[688214240646158935250935994272717905806173440859011072948057589559901493558712171231050380735893022700487314847854021972974295855986056498766153599099047226894588329389195125441576107695854231025903257217951184197057703159890280102655091313694010874100222685937418190572301404287348019658506994157778327693983885792395834761341759243391194076164513194521605868583550035490078335878779720125003453413027187505457625,
  437958154819006959085391147267662166278307721578303398987390588209284910586511736242993656474622323034574565174656016878809112796244910166094110931725046818849342158371919238752240711571913807640380074377506337323873533450375506437626790430290048951776650669745883774337993086833581688154474781367511341859735393398995526648522231674150282676123760089435987124226168623111090615720340020278253532654489471192600343,
  725189100712421307890263609791492675601254905149382275069917575689050284778374861540640906910747005787478398967973305450791951899855733791012285155534518177807921597554323263572646991501759146955070136470351598544838455765008463919897673412670796252196271497229394400607956201605949893300641525509408347247848223308264323199636738248847318452971329044566670541199256107206199756117205807787162850532953068481045663,
  629073722314347955076709324993211926934482772877349698376174963075734313074602347331007573931650307841354118871526058936744230879031684346965122970111460632807020716300652462087562352805266063953974189065866754155895442697503998028555004310116729038718855382134391637661517599471176592012876460520790958472511504375241710119631064347509064862954952557272875217959639749499338088396465086747002445870379502018417460,
  369869776307681703736733633763841018973193898981095409636552166828780248800134630954054961640357598986941296565323306477032212588612709571793235454212653500804700621078976704023434830514806723466492637647542189856943162865914206289834538063947238545733492646509634053882630121441473615278965300052075970198618121645825202888665666087247795818697458825920274152270108836762419685445001088674330715105399222105080272,
  661108460142476644848663289056477082897748826792848808645214853527780154565588959232400866387768765100263486560779894992729514742893110136900065700572896678677694799131131054619679016707103505670723567966703564878710843571374289857974503064154007989227470407346581818376649933335676806449907483172509677506646739816103566131820584634293889156973611628609067565219271013934322689046384245866302445418694363571767547,
  88539632063243943344582947092826034534636617825372238906987481417177772975587]

private def localReplay444_model : ClippedChartReplay 64 99 32 0 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![0,1,2],![1,0,2]],![![true,true,true],![true,true,false],![true,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (31/21:ℚ) localReplay444_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(51814396473/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(9703209677687/10000000000000:ℚ),(348604718787/2500000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(9434026652953/10000000000000:ℚ),(617787743521/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2050406932893/2500000000000:ℚ),(2198791383689/5000000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(3/8:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1226235697303/1250000000000:ℚ),(4838576361/50000000000:ℚ),(83550496187/1875000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8711550119403/10000000000000:ℚ),(844434497929/2500000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(3/8:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(9042998841009/10000000000000:ℚ),(112977996449/375000000000:ℚ),(83550496187/1875000000000:ℚ)⟩⟩,⟨⟨(3/8:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(9489857876213/10000000000000:ℚ),(113820154881/625000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8865886394799/10000000000000:ℚ),(792989072797/2500000000000:ℚ),(40038613721/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(718178295591/1000000000000:ℚ),(1058091317/1953125000:ℚ),(40038613721/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(51814396473/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7121851197247/10000000000000:ℚ),(2084234503131/5000000000000:ℚ),(1566087749783/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(3/8:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(385181622357/400000000000:ℚ),(422273837549/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(3/8:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1226235697303/1250000000000:ℚ),(4838576361/50000000000:ℚ),(83550496187/1875000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(942791009861/1250000000000:ℚ),(2084234503131/5000000000000:ℚ),(572805434071/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7792179692861/10000000000000:ℚ),(145880382319/312500000000:ℚ),(161476910049/1250000000000:ℚ)⟩⟩,⟨⟨(3/8:ℚ),(7/16:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9579335982317/10000000000000:ℚ),(98907137197/625000000000:ℚ),(18430516463/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(5/8:ℚ)⟩,⟨(3872140705719/5000000000000:ℚ),(2084234503131/5000000000000:ℚ),(117957191949/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(5/8:ℚ)⟩,⟨(8191850494029/10000000000000:ℚ),(139589012333/312500000000:ℚ),(86724689701/1250000000000:ℚ)⟩⟩,⟨⟨(7/16:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9370553734741/10000000000000:ℚ),(25746634513/125000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(5/8:ℚ)⟩,⟨(10772173450161/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(7/16:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8832491234297/10000000000000:ℚ),(205599244057/625000000000:ℚ),(18430516463/312500000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(5/8:ℚ)⟩,⟨(8027777302747/10000000000000:ℚ),(792989072797/2500000000000:ℚ),(57920900091/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(5/8:ℚ)⟩,⟨(8191850494029/10000000000000:ℚ),(437512834219/1250000000000:ℚ),(103783952407/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(5/8:ℚ)⟩,⟨(217579036331/312500000000:ℚ),(1237555313777/2500000000000:ℚ),(117957191949/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(10772173450161/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(3/8:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9489857876213/10000000000000:ℚ),(113820154881/625000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(5/8:ℚ),(3/4:ℚ)⟩,⟨(6941018691669/10000000000000:ℚ),(139589012333/312500000000:ℚ),(336891050173/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(5/8:ℚ),(3/4:ℚ)⟩,⟨(7192673491109/10000000000000:ℚ),(145880382319/312500000000:ℚ),(261394610341/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5781194206019/10000000000000:ℚ),(145880382319/312500000000:ℚ),(15520036183/39062500000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(527343750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(527343750001/10000000000000:ℚ),(527343750001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(527343750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(527343750001/10000000000000:ℚ),(527343750001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(527343750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(527343750001/10000000000000:ℚ),(527343750001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(527343750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(527343750001/10000000000000:ℚ),(527343750001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(527343750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(527343750001/10000000000000:ℚ),(527343750001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩],![⟨(527343750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(837402343751/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(527343750001/10000000000000:ℚ),(527343750001/10000000000000:ℚ)⟩,⟨(837402343751/10000000000000:ℚ),(837402343751/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩],![⟨(837402343751/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(837402343751/10000000000000:ℚ),(837402343751/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(837402343751/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(837402343751/10000000000000:ℚ),(837402343751/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(527343750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(527343750001/10000000000000:ℚ),(527343750001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩],![⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def localReplay444_tree : ScopedClippedTree 99 32 :=
  .split 2 true
  (.split 2 false
  (.split 1 false
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 381628907939709957163064211932235729492952132439954090871912230832482149030528896971490535011052227591514710740602762351767991618212479473182112734918942863682169964925787502310227718859788774330842737544431369985397489964309918633652362352423042 (-2691330694629821595636105561/762650500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1478470684188210520444834191422230436518404735959980362197941225475207475841405536769275751828374846358172212689806493483031894512159794067049911836439151991556150243103078810109816947512719292296427769959715000925461579385767981884479644600180994 (-10796039630942149680316071/3050602000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 867166161288622495867497736609138068167710289383462925162100382177010166149033574352745361745331082405348513292084695231769390202117569129292096644768238247906362168806391997965965063720081283090142120150680346413951953767210748305462062850388098 (-33836064858220289030327073/9533131250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1209151144060075320437659643031213858812070592447255519338430988970874074827463612462099516773520334467743130283877356741930813215896771200300322098046730193712911622695482550648821773915714241021132632004426095844842463600421463059495252640268546 (-2708056066669175812224203217/762650500000000000000000000:ℚ) true))))
  (.split 1 false
  (.split 0 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 256159094345376863956192953149130644089838033254742345792648429813376737506257008251469502833174658709237582769991585828903694153019193819767668349638913527854480572743008311999668215205036617849531537333336889247732975037923831675299249182470272 (-220287351748754185881/62500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 873223505415335475268521114848132185314407658062090255926368702111718874253565448574394415029672951639030407442412223205841272262398854233806021234576158270673447010421533356733174207819828827115595170262104186098566597163237094688863337622077698 (-17749640732170264797/5000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 952282323647079239667821048107004467436977560635479082000195101328369134924197769530352629934279208793812173093202230297647144591461910725234300142628321012203273599930549059083962020123338819180997835143216859830814351420603930015570583765254405 (-135675636759174851892443557/38132525000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1315565804065885925851683048703465184866525787709750362502149430819025320622608511426907587329299215838206968341634213572461875503872656534426806319047700818122950793749669786317092765534512829396618484843728699215571580220683880900994542564053122 (-1776502957940292297321/500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1184172996416890253678829205090207843003057949694409812363156323389081583401361258312281394147270279529918022940120753420748797396348635140026833711707197496333370133439284883665538670993136324392357160471072349464500863148894346131757979550306563 (-4427637090020558427363063/1254359375000000000000000:ℚ) true))))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 683855542091940059634324476865439154380333836752324994814706558350933761852220485041608503159589347227360215646135552837228824568241202192437400177306320150738980489621981615366882035568370836698390318786214541454009959785707660471534534288494853 (-1356542718608890356882464463/381325250000000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 1 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 612967047154190304958911900810583089071763546421131627555464736078512903718374566830448699044854570949740661545003465555370120576033754272342520152571287786904354509340812555101603473125175307342961379905027517298298027147457331665180216657838341 (-8872565105565783429/2500000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 814576495192960199881642383918734232925079931986269403199706953840487194519985503454307417057519490376498168546818041751890770589335737598582828753168340053616694122468034245843776857318907378262686404516274120736087184535398636469979881531113733 (-2712403669116035551411753401/762650500000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1088824297066414902009076228109996467708729991969180469433155149757981334837623519478392849448290759747026189440311103643085967828848097051709529103905636636902024713962570239973172841596063709860164738473267815768993755747291935220089502668030209 (-1356757401228450942093130221/381325250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1122873522984523920588600433099725790516536869059118594151513484570358958817329951854813575674079003506890407591374650601335968111741754288823487665973095877103493591449668621584334616794873337462344556752719510754777852132853535500852402523603201 (-271430431901493780529941/76265050000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1181008997521557068431250158884369642229368284202164047476663929612549084611313926311751268906199976951048836197022127664743518618213151269741289267571726613576698659744877689484083261884545239123915555696040816116236176276747100546233314420064513 (-71436348510679670062886127/20069750000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1076415617098521544030984839604418171228925857960542964926923577756726991368356711757068505951754145223224595431196346326493525253271462905779058454247932968456350895718776767731221579889220304596418842743556987200738296520250057863279651020734721 (-887120867832664400667/250000000000000000000:ℚ) true)))))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1356945574163415670976811982979179718820685402310747935773807511237798779243738829069924044632169212475839594527910194505986877169044814820225104274831675653962022321120266826182886736484714950197711842421372158600229972753491355205310166206599298 (-17150206630524246813/5000000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1037226211601397960589422318469319116459814079818559499542065443327669635738165553178389716320188062998776705352804975638433710536085702368162867011045122405203739587968772595177104339732444554979028347033460813467965698079694037910535888750641413 (-169645320042073218049633449/47665656250000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 451153116705720047370964574963118776608813180941367060175070972024237105029930095092129835371842623522641343380099312077560383535678177602905729046026192589713481198590133456810490163749628618755787218233141978946266525924035625188261867404787973 (-1769010380912327239473/500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 906921957308570267530568298443036286852873081840593090819530895536287925741122679531555388025417107036837518995926408160455463340703247494078216434591859174533711977524003853651056768058982261529195609064339620219163789426445119816839110111133957 (-1779601071289921075827/500000000000000000000:ℚ) true)))))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 906225175847265580558804906486217037757803485583046292512775761054223137733347999892908938208376358435349022699674342340206576794989874216451799034127106115960119160656697763929217594347157322402407031647534160153159991436586921726445287855059205 (-1351487906673645307599175209/381325250000000000000000000:ℚ) true)))

private theorem localReplay444_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay444_model.capPower j) (localReplay444_model.caps j) (3:ℚ) := by
  decide +kernel

private def localReplay444_directCaps : Array ℕ := #[460734122396907746746255, 215754679592485380988419, 6953765941425354353, 25857304255615262991983, 568720746875876208617683, 201456102031350204230, 136801763517536788400, 211731992300099540185177, 23639065156279879961341, 23549353447901479439634, 159625587990791023845, 170046763478313105175247, 489211895949747175107925, 284583264001288041137770, 336383845868530689398, 78940547906619883093892, 811532322881395863980, 3873329696567149905, 66472927195819766355196, 3326378125409203055297, 14034499306919298439, 220571117159966792247346, 235065574206023905972824, 57912683099098260656239, 196983548864157424909002, 375809563737285504055607, 148793001146083441198, 717027358546584949116, 1308674008191985724319, 624874363605334882319841, 1042963170778125975513, 285551263939054225808803, 466591456903107853697, 9929493505108441346538, 2164952424051020735238, 58077548631341382642206, 824952566091074022324, 190020389462510407273838, 104141752036623078304, 4671385735121331153670, 91308384016863796670581, 179616407632230036479193, 1477614529426613692339, 207017586757935451554315, 58795908877992065811704, 4094044181190741194097, 4431553615617101543, 143736300045657483387413, 283666815781981205350968, 3799508246824496737925, 265494917550086917296304, 668922434103543346036830, 123507749007589923573, 14290840354599857650072, 53088746077055757427, 754400843982192576038346, 12063497822331387273417, 2623805648312501842966, 5933870811579482691040, 360368899377202066176149, 350736619704048324278414, 2770568972228690076607, 6415433279946750835652, 7285329002682913890710, 411174044335268052593315, 5938050152035695777000, 6379116567718614691603, 5952031092299855818447, 6444742706310672168378, 5933870811579482691040, 358323112140494340656097, 8786614732966687091392, 2981066187288893946720, 94012948848783365160593, 9383073459312483384170, 633397385102159539, 167939977142964637403, 13953736912664206642986, 13381347414426610469685, 462306885299903817817366, 11298307991965242824935, 25890799622713215, 457820741679794513847828, 8295433880820353427897, 8715618200760150292097, 10519220906265024452375, 53269269548763176109251, 565771969545866260083586, 12747168529305249191049, 56140566259493829108242, 22704160330448818638307, 17801234131923946097865, 579121701698192088846501, 59486252512656167758625, 570226930169264016472756, 40182484972649911124354, 68824047405037294905011, 16907023716275965316, 622535699387276870970007]

private def localReplay444_directCoeff (j : Fin 99) (i : Fin 3) : ℤ :=
  let code := localReplay444_supportWords[j.val/16]! >>> (86*(j.val%16))
  (((code >>> (2+28*i.val)) % (2^28)):ℤ)-100000000

private def localReplay444_directUpper (j : Fin 99) (i : Fin 3) : ℕ :=
  (localReplay444_directCaps[j.val]! >>> (27*i.val)) % (2^27)

private abbrev localReplay444_directValid (j : Fin 99) : Prop :=
  (∀ i : Fin 3, (localReplay444_directCoeff j i).natAbs≤100000000 ∧
    (localReplay444_directCoeff j i).natAbs^31≤(100000000:ℕ)^10*(localReplay444_directUpper j i)^21) ∧
  localReplay444_directUpper j 0 + localReplay444_directUpper j 1 + localReplay444_directUpper j 2≤100000000

private def localReplay444_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤99) (j : Fin n) :
    Fin 99 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay444_supportThrough32 : ∀ j : Fin 32,localReplay444_directValid (localReplay444_supportIndex 0 (by decide) j) := by
  decide +kernel

private theorem localReplay444_supportThrough64 : ∀ j : Fin 32,localReplay444_directValid (localReplay444_supportIndex 32 (by decide) j) := by
  decide +kernel

private theorem localReplay444_supportThrough96 : ∀ j : Fin 32,localReplay444_directValid (localReplay444_supportIndex 64 (by decide) j) := by
  decide +kernel

private theorem localReplay444_supportThrough99 : ∀ j : Fin 3,localReplay444_directValid (localReplay444_supportIndex 96 (by decide) j) := by
  decide +kernel

private theorem localReplay444_support_checked : ∀ j,localReplay444_directValid j := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay444_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay444_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h64 : j.val<64
  · let offset : Fin 32 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay444_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay444_supportThrough64 offset
    rwa [atIndex] at valid
  by_cases h96 : j.val<96
  · let offset : Fin 32 := ⟨j.val-64,by omega⟩
    have atIndex : localReplay444_supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := localReplay444_supportThrough96 offset
    rwa [atIndex] at valid
  by_cases h99 : j.val<99
  · let offset : Fin 3 := ⟨j.val-96,by omega⟩
    have atIndex : localReplay444_supportIndex 96 (by decide) offset=j := by
      apply Fin.ext
      change 96+(j.val-96)=j.val
      omega
    have valid := localReplay444_supportThrough99 offset
    rwa [atIndex] at valid
  omega

private def localReplay444_packedTree0 : ScopedClippedTree 99 32 :=
  .split 1 false
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 381628907939709957163064211932235729492952132439954090871912230832482149030528896971490535011052227591514710740602762351767991618212479473182112734918942863682169964925787502310227718859788774330842737544431369985397489964309918633652362352423042 (-2691330694629821595636105561/762650500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1478470684188210520444834191422230436518404735959980362197941225475207475841405536769275751828374846358172212689806493483031894512159794067049911836439151991556150243103078810109816947512719292296427769959715000925461579385767981884479644600180994 (-10796039630942149680316071/3050602000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 867166161288622495867497736609138068167710289383462925162100382177010166149033574352745361745331082405348513292084695231769390202117569129292096644768238247906362168806391997965965063720081283090142120150680346413951953767210748305462062850388098 (-33836064858220289030327073/9533131250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1209151144060075320437659643031213858812070592447255519338430988970874074827463612462099516773520334467743130283877356741930813215896771200300322098046730193712911622695482550648821773915714241021132632004426095844842463600421463059495252640268546 (-2708056066669175812224203217/762650500000000000000000000:ℚ) true)))

private theorem localReplay444_packedTree0OK : localReplay444_packedTree0.check localReplay444_model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false)=true := by
  decide +kernel

private def localReplay444_packedTree1 : ScopedClippedTree 99 32 :=
  .split 0 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 256159094345376863956192953149130644089838033254742345792648429813376737506257008251469502833174658709237582769991585828903694153019193819767668349638913527854480572743008311999668215205036617849531537333336889247732975037923831675299249182470272 (-220287351748754185881/62500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 873223505415335475268521114848132185314407658062090255926368702111718874253565448574394415029672951639030407442412223205841272262398854233806021234576158270673447010421533356733174207819828827115595170262104186098566597163237094688863337622077698 (-17749640732170264797/5000000000000000000:ℚ) true))

private theorem localReplay444_packedTree1OK : localReplay444_packedTree1.check localReplay444_model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false true).bisect 1 false false)=true := by
  decide +kernel

private def localReplay444_packedTree2 : ScopedClippedTree 99 32 :=
  .split 2 false
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 952282323647079239667821048107004467436977560635479082000195101328369134924197769530352629934279208793812173093202230297647144591461910725234300142628321012203273599930549059083962020123338819180997835143216859830814351420603930015570583765254405 (-135675636759174851892443557/38132525000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1315565804065885925851683048703465184866525787709750362502149430819025320622608511426907587329299215838206968341634213572461875503872656534426806319047700818122950793749669786317092765534512829396618484843728699215571580220683880900994542564053122 (-1776502957940292297321/500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1184172996416890253678829205090207843003057949694409812363156323389081583401361258312281394147270279529918022940120753420748797396348635140026833711707197496333370133439284883665538670993136324392357160471072349464500863148894346131757979550306563 (-4427637090020558427363063/1254359375000000000000000:ℚ) true))))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 683855542091940059634324476865439154380333836752324994814706558350933761852220485041608503159589347227360215646135552837228824568241202192437400177306320150738980489621981615366882035568370836698390318786214541454009959785707660471534534288494853 (-1356542718608890356882464463/381325250000000000000000000:ℚ) true))

private theorem localReplay444_packedTree2OK : localReplay444_packedTree2.check localReplay444_model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false true).bisect 1 false true)=true := by
  decide +kernel

private def localReplay444_packedTree3 : ScopedClippedTree 99 32 :=
  .split 1 false localReplay444_packedTree1 localReplay444_packedTree2

private theorem localReplay444_packedTree3OK : localReplay444_packedTree3.check localReplay444_model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay444_packedTree1OK,localReplay444_packedTree2OK⟩

private def localReplay444_packedTree4 : ScopedClippedTree 99 32 :=
  .split 2 false localReplay444_packedTree0 localReplay444_packedTree3

private theorem localReplay444_packedTree4OK : localReplay444_packedTree4.check localReplay444_model ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay444_packedTree0OK,localReplay444_packedTree3OK⟩

private def localReplay444_packedTree5 : ScopedClippedTree 99 32 :=
  .leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 612967047154190304958911900810583089071763546421131627555464736078512903718374566830448699044854570949740661545003465555370120576033754272342520152571287786904354509340812555101603473125175307342961379905027517298298027147457331665180216657838341 (-8872565105565783429/2500000000000000000:ℚ) true)

private theorem localReplay444_packedTree5OK : localReplay444_packedTree5.check localReplay444_model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 2 true true).bisect 1 true false).bisect 1 false false)=true := by
  decide +kernel

private def localReplay444_packedTree6 : ScopedClippedTree 99 32 :=
  .leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 814576495192960199881642383918734232925079931986269403199706953840487194519985503454307417057519490376498168546818041751890770589335737598582828753168340053616694122468034245843776857318907378262686404516274120736087184535398636469979881531113733 (-2712403669116035551411753401/762650500000000000000000000:ℚ) true)

private theorem localReplay444_packedTree6OK : localReplay444_packedTree6.check localReplay444_model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 2 true true).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def localReplay444_packedTree7 : ScopedClippedTree 99 32 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1088824297066414902009076228109996467708729991969180469433155149757981334837623519478392849448290759747026189440311103643085967828848097051709529103905636636902024713962570239973172841596063709860164738473267815768993755747291935220089502668030209 (-1356757401228450942093130221/381325250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1122873522984523920588600433099725790516536869059118594151513484570358958817329951854813575674079003506890407591374650601335968111741754288823487665973095877103493591449668621584334616794873337462344556752719510754777852132853535500852402523603201 (-271430431901493780529941/76265050000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1181008997521557068431250158884369642229368284202164047476663929612549084611313926311751268906199976951048836197022127664743518618213151269741289267571726613576698659744877689484083261884545239123915555696040816116236176276747100546233314420064513 (-71436348510679670062886127/20069750000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1076415617098521544030984839604418171228925857960542964926923577756726991368356711757068505951754145223224595431196346326493525253271462905779058454247932968456350895718776767731221579889220304596418842743556987200738296520250057863279651020734721 (-887120867832664400667/250000000000000000000:ℚ) true))))

private theorem localReplay444_packedTree7OK : localReplay444_packedTree7.check localReplay444_model ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 2 true true).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 1 false true).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def localReplay444_packedTree8 : ScopedClippedTree 99 32 :=
  .leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1356945574163415670976811982979179718820685402310747935773807511237798779243738829069924044632169212475839594527910194505986877169044814820225104274831675653962022321120266826182886736484714950197711842421372158600229972753491355205310166206599298 (-17150206630524246813/5000000000000000000:ℚ) true)

private theorem localReplay444_packedTree8OK : localReplay444_packedTree8.check localReplay444_model ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 2 true true).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 1 false true).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def localReplay444_packedTree9 : ScopedClippedTree 99 32 :=
  .split 0 true localReplay444_packedTree7 localReplay444_packedTree8

private theorem localReplay444_packedTree9OK : localReplay444_packedTree9.check localReplay444_model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 2 true true).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 1 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay444_packedTree7OK,localReplay444_packedTree8OK⟩

private def localReplay444_packedTree10 : ScopedClippedTree 99 32 :=
  .leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1037226211601397960589422318469319116459814079818559499542065443327669635738165553178389716320188062998776705352804975638433710536085702368162867011045122405203739587968772595177104339732444554979028347033460813467965698079694037910535888750641413 (-169645320042073218049633449/47665656250000000000000000:ℚ) true)

private theorem localReplay444_packedTree10OK : localReplay444_packedTree10.check localReplay444_model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 2 true true).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def localReplay444_packedTree11 : ScopedClippedTree 99 32 :=
  .split 2 true localReplay444_packedTree9 localReplay444_packedTree10

private theorem localReplay444_packedTree11OK : localReplay444_packedTree11.check localReplay444_model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 2 true true).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay444_packedTree9OK,localReplay444_packedTree10OK⟩

private def localReplay444_packedTree12 : ScopedClippedTree 99 32 :=
  .split 1 false localReplay444_packedTree6 localReplay444_packedTree11

private theorem localReplay444_packedTree12OK : localReplay444_packedTree12.check localReplay444_model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 2 true true).bisect 1 true false).bisect 1 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay444_packedTree6OK,localReplay444_packedTree11OK⟩

private def localReplay444_packedTree13 : ScopedClippedTree 99 32 :=
  .split 1 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 451153116705720047370964574963118776608813180941367060175070972024237105029930095092129835371842623522641343380099312077560383535678177602905729046026192589713481198590133456810490163749628618755787218233141978946266525924035625188261867404787973 (-1769010380912327239473/500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 906921957308570267530568298443036286852873081840593090819530895536287925741122679531555388025417107036837518995926408160455463340703247494078216434591859174533711977524003853651056768058982261529195609064339620219163789426445119816839110111133957 (-1779601071289921075827/500000000000000000000:ℚ) true))

private theorem localReplay444_packedTree13OK : localReplay444_packedTree13.check localReplay444_model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 2 true true).bisect 1 true false).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def localReplay444_packedTree14 : ScopedClippedTree 99 32 :=
  .split 2 true localReplay444_packedTree12 localReplay444_packedTree13

private theorem localReplay444_packedTree14OK : localReplay444_packedTree14.check localReplay444_model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 2 true true).bisect 1 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay444_packedTree12OK,localReplay444_packedTree13OK⟩

private def localReplay444_packedTree15 : ScopedClippedTree 99 32 :=
  .split 1 false localReplay444_packedTree5 localReplay444_packedTree14

private theorem localReplay444_packedTree15OK : localReplay444_packedTree15.check localReplay444_model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 2 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay444_packedTree5OK,localReplay444_packedTree14OK⟩

private def localReplay444_packedTree16 : ScopedClippedTree 99 32 :=
  .leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 906225175847265580558804906486217037757803485583046292512775761054223137733347999892908938208376358435349022699674342340206576794989874216451799034127106115960119160656697763929217594347157322402407031647534160153159991436586921726445287855059205 (-1351487906673645307599175209/381325250000000000000000000:ℚ) true)

private theorem localReplay444_packedTree16OK : localReplay444_packedTree16.check localReplay444_model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 2 true true).bisect 1 true true)=true := by
  decide +kernel

private def localReplay444_packedTree17 : ScopedClippedTree 99 32 :=
  .split 1 true localReplay444_packedTree15 localReplay444_packedTree16

private theorem localReplay444_packedTree17OK : localReplay444_packedTree17.check localReplay444_model ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay444_packedTree15OK,localReplay444_packedTree16OK⟩

private def localReplay444_packedTree18 : ScopedClippedTree 99 32 :=
  .split 2 true localReplay444_packedTree4 localReplay444_packedTree17

private theorem localReplay444_packedTree18OK : localReplay444_packedTree18.check localReplay444_model (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay444_packedTree4OK,localReplay444_packedTree17OK⟩

private theorem localReplay444_tree_checked : localReplay444_tree.check localReplay444_model (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false)=true := by
  rw [show localReplay444_tree=localReplay444_packedTree18 from rfl]
  exact localReplay444_packedTree18OK

private theorem localReplay444_scoped_sound_of_rows {n ns nc : ℕ} {M : ClippedChartReplay n ns nc 0}
    {p : ℝ} {a : ℚ} {X : Matrix3} (base : ClippedRowsHold M p a X) {R : RatioRanges}
    (hR : R.Contains X M.core.orders M.core.signs) (localReplay444_tree : ScopedClippedTree ns nc)
    (banks : localReplay444_tree.BanksSound M p X R) (checking : localReplay444_tree.check M R=true) : False := by
  induction localReplay444_tree generalizing R with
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

private theorem localReplay444_numeric300Collision46ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTeaGrouped4Support16 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay444_model.core.parameters p X localReplay444_model.core.orders localReplay444_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay444_model.core.signs i (localReplay444_model.core.orders i 0))
    (bank : localReplay444_tree.BanksSound localReplay444_model p X (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false))
    (ranges : (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).Contains X localReplay444_model.core.orders localReplay444_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(3 : ℝ) by norm_num).trans_le hL
  have hCore : ClippedRowsHold localReplay444_model p (3:ℚ) X := by
    refine ⟨chart,by norm_num,(by simpa using hL),localReplay444_cap_checked,mainPos,fun j => Fin.elim0 j,?_,?_⟩
    · simp only [localReplay444_model,asRow,Row.eval]
      simp
    · intro j
      apply lpSupportRow_of_norm_support
      intro x
      have h := localReplay444_support_checked j
      have power (i : Fin 3) :
          (localReplay444_directCoeff j i).natAbs^31 * (100000000:ℕ)^21 ≤
            (localReplay444_directUpper j i)^21 * (100000000:ℕ)^31 := by
        have H := Nat.mul_le_mul_right ((100000000:ℕ)^21) (h.1 i).2
        convert H using 1
        rw [show (31:ℕ)=10+21 from rfl,pow_add]
        ac_rfl
      have bound := integer_support_interval (b := (31/10:ℝ)) (m := 31) (n := 21) (D := 100000000)
        (by norm_num) (by norm_num) pPositive (by norm_num) hU (by norm_num)
        (localReplay444_directCoeff j) (localReplay444_directUpper j) (fun i => (h.1 i).1) power h.2 x
      change (∑ i : Fin 3, (((localReplay444_directCoeff j i : ℚ)/100000000 : ℚ) : ℝ)*x i) ≤ lpNorm p x
      norm_num only [Nat.cast_ofNat] at bound
      simpa only [Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat] using bound
  exact localReplay444_scoped_sound_of_rows hCore ranges localReplay444_tree bank localReplay444_tree_checked

theorem exclude300Collision46ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTeaGrouped4Support16 {p : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
    (ordered : OrderedChart p (localReplay444_model.core.parameters.k:ℝ) (localReplay444_model.core.parameters.A:ℝ)
      (localReplay444_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay444_model.core.orders localReplay444_model.core.signs)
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
    (region : (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).Contains (pairOrbitRow P) localReplay444_model.core.orders localReplay444_model.core.signs) : False := by
  have hA : (localReplay444_model.core.parameters.A:ℝ)<3 := by
    change (((2525301/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<localReplay444_model.core.parameters.k := by
    change (1:ℝ)<(((27331/25000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<localReplay444_model.core.parameters.d := by
    change (0:ℝ)<(((693361/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay444_model.core.parameters.firstTail:ℝ)=(251984209979/200000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)=(251984209979/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay444_model.core.parameters.firstTail:ℝ)+(localReplay444_model.core.parameters.secondTail:ℝ)=(576899828123/400000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)+(((14586281633/80000000000:ℚ):ℚ):ℝ)=(576899828123/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (3 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(251984209979/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(3:ℚ)) ⟨251984209979, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(576899828123/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(3:ℚ)) ⟨576899828123, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay444_model.core.signs i (localReplay444_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply localReplay444_numeric300Collision46ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTeaGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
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
        · exact fun _ j => Fin.elim0 j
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
    · constructor
      · exact fun _ j => Fin.elim0 j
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
              · exact fun _ j => Fin.elim0 j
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
          · exact fun _ j => Fin.elim0 j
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
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay445_supportWords : Array ℕ := #[615489337958401871932178018600659266716489452753573112110228239563309328309610797343339201924318330575005356480626078608155854749342037719721511516847868504624569847128842039667171840024154135495865998606316564193626343827320011578476974021536417972277546178240399296654613205160675183738598827609073103185275445583496403294087659294489357398456512501261102864618095232456990792653492058828087595182853631293994863,
  438463423684318706876945366010523561579171853477366154580203617118356529951130668621813844929264429091814517295712048785463631951092676308688575068882451638061503185752485045834569717681022876846265370753659261438283451976752650341495085639366133999374384499193829164314524102799468064961070600395621999389104187299893723923213519915676400444533696590800497085252707932329262832158571167884418480063948766765781586,
  618639981654151896849997729342991154639131387017483761243166587402766684425298779509957020707653750438409260263441487939364017799431116845850986268189713446183174535959969322830026064278682894293435615091636830803868795360048638723497378717402274658487175757600398367585834263293529409434217175208291218631730477681310044257543703956697350483127061706421867411224075637595402078800334773388141720158696376488852422,
  616738831431580323557249683214778436243924639258663400837685353328772496320851670974197738227961741746052272079842232037443208029753623054029796672692130514611443845415142010830179905383000192074758398754860505002295018067354967796650707069722577517977486453726817980610473406235354661549895921293979732705145173219151788017100008371680800255991433875040129518669114471974050020609941358443843765902316498329691342,
  8251150437899362626290230708571402034416880885345365421117945925038328757441202369478984743365066750715]

private def localReplay445_model : ClippedChartReplay 64 68 11 0 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![0,1,2],![1,0,2]],![![true,true,true],![true,true,false],![true,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (31/21:ℚ) localReplay445_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(1/2:ℚ),(5/8:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8191850494029/10000000000000:ℚ),(138035538827/312500000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(5/8:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8980833331541/10000000000000:ℚ),(35489644593/125000000000:ℚ),(661938628003/6250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(5/8:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7192673491109/10000000000000:ℚ),(1781321035041/3125000000000:ℚ),(661938628003/6250000000000:ℚ)⟩⟩,⟨⟨(5/8:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2076906325299/2500000000000:ℚ),(489538051999/1250000000000:ℚ),(1017316715621/7500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2050406932893/2500000000000:ℚ),(2198791383689/5000000000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8711550119403/10000000000000:ℚ),(844434497929/2500000000000:ℚ),(1017316715621/7500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(718178295591/1000000000000:ℚ),(1058091317/1953125000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(7/8:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(6180101674739/10000000000000:ℚ),(5064751938451/7500000000000:ℚ),(1017316715621/7500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(7/8:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3764912803551/5000000000000:ℚ),(154792833587/312500000000:ℚ),(282364698057/1750000000000:ℚ)⟩⟩,⟨⟨(7/8:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3358863043827/5000000000000:ℚ),(183796387853/312500000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2441406250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2441406250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(6699218750001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(6699218750001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(6699218750001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def localReplay445_tree : ScopedClippedTree 68 11 :=
  .split 0 false
  (.split 2 false
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2148906664186880060538206030250861692947442737697713993498953632773714180746196567876488930786085132066201896866492977555476943034071343422878714273816864518309038743840264667245482474780596173867322608614438412118692512301595162152605232560795904 (-8894297993099844429/2500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2857720192878539031431131762381119469909214566783799553162656728038729473832149122400145134604725631464814329788969261736679394252448788932711260418783453188282239081715574112434901860747599575614249961941326405430493298703295752879173448441491715 (-13546210554929283504581233947/3813252500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1227299994671286009883323519971073091547101587244916515042663347488800851943207410518675073233897746173597117254819539115849883352662347626313024418019884650175597711513359214978090560021668593643952562979839291959429635227922583460792293102358785 (-8893482453470180977953/2500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1949425901615012752096209207546635945118865739580440678784403763689361345536226355444092383884937498434414198031629597871742579684906897961838556259485303818702563372622032572865578187273132412222445906914192460431665426519609512226611761873461508 (-2714206898710346925982511207/762650500000000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1481302740990056139258850143347221129076307508607061165147712568822721361621310167152656865404621369091750124702466330451485680925021038576371936124861838685195917305209952157175472957503041684310338957888844741464750009959839647752082264867864836 (-885937039702322428639/250000000000000000000:ℚ) true)))))
  (.split 2 false
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2735794064298242194138076317685118047265027159580108219909259779168448946888696780743535189331197900596129491450385033925141424588456096898484527236358312256388856368033966185794884026535656465989881592730648715340549430839959517026330614390616328 (-270837810314131087004092557/76265050000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2969653702751743545531700344367050527463278233643973167486175468618215694765130424959967792595394424465072707641826488188571233442882209018845472977892699715828728825329303638083109072538318055974788073434676469521802124509539064551489092098191626 (-2709153532348480127104858221/762650500000000000000000000:ℚ) true)))
  (.split 0 false
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2477636467767571722716469927290427362381879765811915885069981047904800220506636946924398416321243945095715452526109965796708881058812063296638546911726702892860397650882719657012004475586715606282401316787296686825505435562927776257765082696577289 (-169503938642040095081513127/47665656250000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1843141033468261712999657795054278479475712032590224390186427620255213793621967902922726086628349836640635798511093820125175538467905157185229618789994420631313317122173240701161298067392310068378410087047174083711332034595718238012510108965671041 (-6203072711413990550529/1750000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2420707096388016272940482061051273647184053377206442167461774626529870138028984751523895536767939083900411128461283974732900382790828675434785130008056484520079091971499834459223862312806029146098710996543529640052122309306061742592201171568738570 (-339309365435182619718711583/95331312500000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2130774092907781229306584619057039277744767303042192314823432801140032702419064020018212560726695026593587093891665066222362350603972867611017413219638672053672089122369676763795950449435972057702050053423085867252683428582672783975620797484892426 (-11116413754503758403/3125000000000000000:ℚ) true)))))

private theorem localReplay445_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay445_model.capPower j) (localReplay445_model.caps j) (3:ℚ) := by
  decide +kernel

private def localReplay445_directCaps : Array ℕ := #[128296938230264981, 392209723164290868595, 13714536885548796145011, 14320505080760598825583, 490892606854397514790, 286741946665468134454819, 568720746875876208617683, 207169007302845948823, 415952164338139959557384, 372267868331749462990, 522435850913931698726, 284614535621313905059914, 11137901260415479270100, 596204897356140542054445, 1815196284506869786973, 161537914252012493105, 3550547876845441946321, 566139100437203305566975, 604358736380987225235830, 2206835907295781607078, 1252991550117068524267, 496756284452478645657133, 52227117806660220859, 94012948848783365160593, 633397385102159539, 663735957779919222180768, 374222252946194217722746, 204150004716430245803, 6447893659040823139075, 505046743084547127587887, 249918553456796476147, 284344803644830943548185, 1178592467431098305454, 448409748668210051313004, 5523876107267722615096, 5552969258321011161911, 174331968698339000053, 318446253877720909173, 5033740203224387551115, 435106491898526357077346, 493927683029654987911954, 1965533493181596626983, 423771743592922401608512, 4708742475116493422514, 624874363605334882319841, 9486825334968332996, 283475930020061267334945, 1172497094866389823155, 4583457475784940174893, 501047942731957426805602, 263357078311403272981, 243829506058970738531, 9383073459312483384170, 24808042547775744609191, 484566550935817330745106, 68800943291207263543, 871875669024050511977423, 796949702508782138310, 519573158211620005194702, 10835354458735491461569, 451318493183149738054126, 482013370854117918746623, 165612030089827041206, 490519116793983155103, 208251558429295940330, 485156595652232629995, 175884157183930406884234, 435063325709609270299250]

private def localReplay445_directCoeff (j : Fin 68) (i : Fin 3) : ℤ :=
  let code := localReplay445_supportWords[j.val/16]! >>> (86*(j.val%16))
  (((code >>> (2+28*i.val)) % (2^28)):ℤ)-100000000

private def localReplay445_directUpper (j : Fin 68) (i : Fin 3) : ℕ :=
  (localReplay445_directCaps[j.val]! >>> (27*i.val)) % (2^27)

private abbrev localReplay445_directValid (j : Fin 68) : Prop :=
  (∀ i : Fin 3, (localReplay445_directCoeff j i).natAbs≤100000000 ∧
    (localReplay445_directCoeff j i).natAbs^31≤(100000000:ℕ)^10*(localReplay445_directUpper j i)^21) ∧
  localReplay445_directUpper j 0 + localReplay445_directUpper j 1 + localReplay445_directUpper j 2≤100000000

private def localReplay445_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤68) (j : Fin n) :
    Fin 68 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay445_supportThrough32 : ∀ j : Fin 32,localReplay445_directValid (localReplay445_supportIndex 0 (by decide) j) := by
  decide +kernel

private theorem localReplay445_supportThrough64 : ∀ j : Fin 32,localReplay445_directValid (localReplay445_supportIndex 32 (by decide) j) := by
  decide +kernel

private theorem localReplay445_supportThrough68 : ∀ j : Fin 4,localReplay445_directValid (localReplay445_supportIndex 64 (by decide) j) := by
  decide +kernel

private theorem localReplay445_support_checked : ∀ j,localReplay445_directValid j := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay445_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay445_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h64 : j.val<64
  · let offset : Fin 32 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay445_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay445_supportThrough64 offset
    rwa [atIndex] at valid
  by_cases h68 : j.val<68
  · let offset : Fin 4 := ⟨j.val-64,by omega⟩
    have atIndex : localReplay445_supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := localReplay445_supportThrough68 offset
    rwa [atIndex] at valid
  omega

private def localReplay445_packedTree0 : ScopedClippedTree 68 11 :=
  .split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2148906664186880060538206030250861692947442737697713993498953632773714180746196567876488930786085132066201896866492977555476943034071343422878714273816864518309038743840264667245482474780596173867322608614438412118692512301595162152605232560795904 (-8894297993099844429/2500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2857720192878539031431131762381119469909214566783799553162656728038729473832149122400145134604725631464814329788969261736679394252448788932711260418783453188282239081715574112434901860747599575614249961941326405430493298703295752879173448441491715 (-13546210554929283504581233947/3813252500000000000000000000:ℚ) true))

private theorem localReplay445_packedTree0OK : localReplay445_packedTree0.check localReplay445_model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 false false).bisect 2 false false)=true := by
  decide +kernel

private def localReplay445_packedTree1 : ScopedClippedTree 68 11 :=
  .split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1227299994671286009883323519971073091547101587244916515042663347488800851943207410518675073233897746173597117254819539115849883352662347626313024418019884650175597711513359214978090560021668593643952562979839291959429635227922583460792293102358785 (-8893482453470180977953/2500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1949425901615012752096209207546635945118865739580440678784403763689361345536226355444092383884937498434414198031629597871742579684906897961838556259485303818702563372622032572865578187273132412222445906914192460431665426519609512226611761873461508 (-2714206898710346925982511207/762650500000000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1481302740990056139258850143347221129076307508607061165147712568822721361621310167152656865404621369091750124702466330451485680925021038576371936124861838685195917305209952157175472957503041684310338957888844741464750009959839647752082264867864836 (-885937039702322428639/250000000000000000000:ℚ) true)))

private theorem localReplay445_packedTree1OK : localReplay445_packedTree1.check localReplay445_model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 false false).bisect 2 false true)=true := by
  decide +kernel

private def localReplay445_packedTree2 : ScopedClippedTree 68 11 :=
  .split 2 false localReplay445_packedTree0 localReplay445_packedTree1

private theorem localReplay445_packedTree2OK : localReplay445_packedTree2.check localReplay445_model ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay445_packedTree0OK,localReplay445_packedTree1OK⟩

private def localReplay445_packedTree3 : ScopedClippedTree 68 11 :=
  .split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2735794064298242194138076317685118047265027159580108219909259779168448946888696780743535189331197900596129491450385033925141424588456096898484527236358312256388856368033966185794884026535656465989881592730648715340549430839959517026330614390616328 (-270837810314131087004092557/76265050000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2969653702751743545531700344367050527463278233643973167486175468618215694765130424959967792595394424465072707641826488188571233442882209018845472977892699715828728825329303638083109072538318055974788073434676469521802124509539064551489092098191626 (-2709153532348480127104858221/762650500000000000000000000:ℚ) true))

private theorem localReplay445_packedTree3OK : localReplay445_packedTree3.check localReplay445_model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 false true).bisect 2 false false)=true := by
  decide +kernel

private def localReplay445_packedTree4 : ScopedClippedTree 68 11 :=
  .split 0 false
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2477636467767571722716469927290427362381879765811915885069981047904800220506636946924398416321243945095715452526109965796708881058812063296638546911726702892860397650882719657012004475586715606282401316787296686825505435562927776257765082696577289 (-169503938642040095081513127/47665656250000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1843141033468261712999657795054278479475712032590224390186427620255213793621967902922726086628349836640635798511093820125175538467905157185229618789994420631313317122173240701161298067392310068378410087047174083711332034595718238012510108965671041 (-6203072711413990550529/1750000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2420707096388016272940482061051273647184053377206442167461774626529870138028984751523895536767939083900411128461283974732900382790828675434785130008056484520079091971499834459223862312806029146098710996543529640052122309306061742592201171568738570 (-339309365435182619718711583/95331312500000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2130774092907781229306584619057039277744767303042192314823432801140032702419064020018212560726695026593587093891665066222362350603972867611017413219638672053672089122369676763795950449435972057702050053423085867252683428582672783975620797484892426 (-11116413754503758403/3125000000000000000:ℚ) true)))

private theorem localReplay445_packedTree4OK : localReplay445_packedTree4.check localReplay445_model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 false true).bisect 2 false true)=true := by
  decide +kernel

private def localReplay445_packedTree5 : ScopedClippedTree 68 11 :=
  .split 2 false localReplay445_packedTree3 localReplay445_packedTree4

private theorem localReplay445_packedTree5OK : localReplay445_packedTree5.check localReplay445_model ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay445_packedTree3OK,localReplay445_packedTree4OK⟩

private def localReplay445_packedTree6 : ScopedClippedTree 68 11 :=
  .split 0 false localReplay445_packedTree2 localReplay445_packedTree5

private theorem localReplay445_packedTree6OK : localReplay445_packedTree6.check localReplay445_model (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay445_packedTree2OK,localReplay445_packedTree5OK⟩

private theorem localReplay445_tree_checked : localReplay445_tree.check localReplay445_model (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true)=true := by
  rw [show localReplay445_tree=localReplay445_packedTree6 from rfl]
  exact localReplay445_packedTree6OK

private theorem localReplay445_scoped_sound_of_rows {n ns nc : ℕ} {M : ClippedChartReplay n ns nc 0}
    {p : ℝ} {a : ℚ} {X : Matrix3} (base : ClippedRowsHold M p a X) {R : RatioRanges}
    (hR : R.Contains X M.core.orders M.core.signs) (localReplay445_tree : ScopedClippedTree ns nc)
    (banks : localReplay445_tree.BanksSound M p X R) (checking : localReplay445_tree.check M R=true) : False := by
  induction localReplay445_tree generalizing R with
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

private theorem localReplay445_numeric300Collision46ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTebGrouped4Support16 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay445_model.core.parameters p X localReplay445_model.core.orders localReplay445_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay445_model.core.signs i (localReplay445_model.core.orders i 0))
    (bank : localReplay445_tree.BanksSound localReplay445_model p X (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true))
    (ranges : (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).Contains X localReplay445_model.core.orders localReplay445_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(3 : ℝ) by norm_num).trans_le hL
  have hCore : ClippedRowsHold localReplay445_model p (3:ℚ) X := by
    refine ⟨chart,by norm_num,(by simpa using hL),localReplay445_cap_checked,mainPos,fun j => Fin.elim0 j,?_,?_⟩
    · simp only [localReplay445_model,asRow,Row.eval]
      simp
    · intro j
      apply lpSupportRow_of_norm_support
      intro x
      have h := localReplay445_support_checked j
      have power (i : Fin 3) :
          (localReplay445_directCoeff j i).natAbs^31 * (100000000:ℕ)^21 ≤
            (localReplay445_directUpper j i)^21 * (100000000:ℕ)^31 := by
        have H := Nat.mul_le_mul_right ((100000000:ℕ)^21) (h.1 i).2
        convert H using 1
        rw [show (31:ℕ)=10+21 from rfl,pow_add]
        ac_rfl
      have bound := integer_support_interval (b := (31/10:ℝ)) (m := 31) (n := 21) (D := 100000000)
        (by norm_num) (by norm_num) pPositive (by norm_num) hU (by norm_num)
        (localReplay445_directCoeff j) (localReplay445_directUpper j) (fun i => (h.1 i).1) power h.2 x
      change (∑ i : Fin 3, (((localReplay445_directCoeff j i : ℚ)/100000000 : ℚ) : ℝ)*x i) ≤ lpNorm p x
      norm_num only [Nat.cast_ofNat] at bound
      simpa only [Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat] using bound
  exact localReplay445_scoped_sound_of_rows hCore ranges localReplay445_tree bank localReplay445_tree_checked

theorem exclude300Collision46ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTebGrouped4Support16 {p : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
    (ordered : OrderedChart p (localReplay445_model.core.parameters.k:ℝ) (localReplay445_model.core.parameters.A:ℝ)
      (localReplay445_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay445_model.core.orders localReplay445_model.core.signs)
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
    (region : (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).Contains (pairOrbitRow P) localReplay445_model.core.orders localReplay445_model.core.signs) : False := by
  have hA : (localReplay445_model.core.parameters.A:ℝ)<3 := by
    change (((2525301/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<localReplay445_model.core.parameters.k := by
    change (1:ℝ)<(((27331/25000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<localReplay445_model.core.parameters.d := by
    change (0:ℝ)<(((693361/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay445_model.core.parameters.firstTail:ℝ)=(251984209979/200000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)=(251984209979/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay445_model.core.parameters.firstTail:ℝ)+(localReplay445_model.core.parameters.secondTail:ℝ)=(576899828123/400000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)+(((14586281633/80000000000:ℚ):ℚ):ℝ)=(576899828123/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (3 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(251984209979/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(3:ℚ)) ⟨251984209979, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(576899828123/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(3:ℚ)) ⟨576899828123, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay445_model.core.signs i (localReplay445_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply localReplay445_numeric300Collision46ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTebGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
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
        · exact fun _ j => Fin.elim0 j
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
        · exact fun _ j => Fin.elim0 j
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
        · exact fun _ j => Fin.elim0 j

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

private def localReplay446_supportWords : Array ℕ := #[491102467461189901565884286758735963357351305707272711010706591989108158109337936552007478821082069957734877975386934123529941449601918175885416006549232308463123989068565399491632972709813561711547143283606049002566239958074266395631797622668056959133462154403254328850814531181997441332303162244558238313166636180816390861909986879863263763809327211469005359493163899456261206823516675585349418378129165505862130,
  617407142347911852632324685350588602989110132293243147602102854915011902595898537580466798098676468937546540628750019268865520150655529447802667267668393833595019173550294576090130478974751008045874228418491496387106603056667129780548213629511691701633072647525020122260789334210648080282469279211739710115961561217133039129025832525748297361802859948798498941656286682380803926234108779466081665730965145717897123,
  504546314012173564487889000082246319403766727248333428795731211946196021544375840180787394719141440201965806086340039158839767709888793310404008463841371395028278416414681339662009719306636908297277595884820652762141869358342343666404699929325941642620455327364191591419708788878395915415890060282983686464202277055584650835110745362583211997175791344598686237105710364083842311195543173482016070898209928394625649,
  622663054174798920640596660657890299258151266940311295623059706961344585772618776315934158167691609287854424958536135578120267560263558389683048578255750735602113125506079944866424746081748781858847044933303644151197230604919602207806121034043997081762919691006461325608433562487504467417720453361792352558620749193473792340739326332808838142601231516327848055541736059020897594857369102460070885652190347486275651,
  628916190242891711895167549050933574053266512936729483501619287858870430602676174790992960654066503568347926742345229929925878065913122927640021451508155991070436097290564770313676263878770727050011258380253029182420371552115324354216735556778018305656071794009575976928863779201911875957323744095913297800690283002053085310658268366001840586584961986221305099177824782052428208228684369438183484290426730832378553,
  632690596104987099215408470922978143249609243686941893742620497910405582075504040189377545991010547465350767917531779676203144420770513628414246608117305847982725884200946622301570682949015947821568502798563631048119244435404537664450209810204268285795535779951869257014791971325801795207251337697529511521544441010856965206504252628789921445989534175540133489598906471567400580767423580007087422906653632346247607,
  502785985746177476458783110141375688683420251863148892142789509112026864837789503627999978698500782698260543956683836982643192559339205772071180145241962885297043963465917166130484080356334495936597666631003715758654512315377653618045000528687743056882126513599448153646511590713722219751993983626545684933351513725110583517688435691381671034885910608303192506873385802425941116928221950294108168775266116953280720,
  521678258388500920157344726175435815925941297308848672724221782673820198644903308993820552830475700429609168585458078681070270880473964395135426574466851336953946309553384525543032570396562413598418910609224832125051935090489032946909879350913135491550894047266685010370770764833811223651627692385136409566318141702158438967259112176981506757965518434281832660925138280413014736783145497859477631572858218927019160,
  533000671089753721235396861077726857683710124475106358003599865101359479434769193133150379097288100441283933336510526181173094319446155410827056184429146949981262409895350911879202213358586069204647969820590024449642372560265954943387284797614224698045139920981362063963335198165349159315841069294193412167452643763627454630594256372513025146016496922083407597446329841364192697015055293547932371822143999143829948,
  2848823132740536057811097880082497532835406883105448]

private def localReplay446_model : ClippedChartReplay 64 146 22 0 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![0,1,2],![1,0,2]],![![true,true,true],![true,true,false],![true,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (31/21:ℚ) localReplay446_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(51814396473/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(5/8:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8980833331541/10000000000000:ℚ),(35489644593/125000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(9703209677687/10000000000000:ℚ),(348604718787/2500000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(5/8:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2076906325299/2500000000000:ℚ),(489538051999/1250000000000:ℚ),(348767088721/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(718178295591/1000000000000:ℚ),(1058091317/1953125000:ℚ),(40038613721/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3717114388807/5000000000000:ℚ),(645622715167/1250000000000:ℚ),(128598727171/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(9/16:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9114329709461/10000000000000:ℚ),(6430447029/25000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8865886394799/10000000000000:ℚ),(792989072797/2500000000000:ℚ),(40038613721/625000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(9434026652953/10000000000000:ℚ),(617787743521/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(9/16:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1151302777819/1250000000000:ℚ),(75042114913/312500000000:ℚ),(361077389001/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8711550119403/10000000000000:ℚ),(844434497929/2500000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(9/16:ℚ),(5/8:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8813962859141/10000000000000:ℚ),(38827054041/125000000000:ℚ),(361077389001/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(5/8:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2273942390609/2500000000000:ℚ),(331909199751/1250000000000:ℚ),(348767088721/5000000000000:ℚ)⟩⟩,⟨⟨(5/8:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4239187187457/5000000000000:ℚ),(230539936523/625000000000:ℚ),(40038613721/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(7/8:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3764912803551/5000000000000:ℚ),(154792833587/312500000000:ℚ),(40038613721/625000000000:ℚ)⟩⟩,⟨⟨(7/8:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(139431559871/200000000000:ℚ),(28138162527/50000000000:ℚ),(128598727171/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(7/8:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(309979415097/400000000000:ℚ),(587791367159/1250000000000:ℚ),(288928942579/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7121851197247/10000000000000:ℚ),(2084234503131/5000000000000:ℚ),(1566087749783/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7792179692861/10000000000000:ℚ),(792989072797/2500000000000:ℚ),(697007805853/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6125338482173/10000000000000:ℚ),(645622715167/1250000000000:ℚ),(1566087749783/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2441406250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1779785156251/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1779785156251/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1779785156251/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1779785156251/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1779785156251/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1779785156251/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(2441406250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def localReplay446_tree : ScopedClippedTree 146 22 :=
  .split 1 true
  (.split 2 false
  (.split 1 false
  (.split 1 false
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1656703506206528852748136465975856338408124615065238348040087379613553720518250095539600982489708872806618023475413289594458051914127063933802647682668643851777287236435640308722168528257716523448726981840417159164304658423603580998599211589890177 (-536830371608804948762436603/152530100000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1357794912501803882798974230418117493237621620519162567580152457741937276980940527421433216110165366171333711840844837129615728046156658203635307999191191603124912937835942124386677623970525706384784524491360471328426819291160106760798631564804355 (-1772386079409361825281/500000000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1893174974657071751315368201866353646872076999841824308474523727556065429851374313059594368144085499245424271393337432342224662908988406852095887326979551492357174997382791074846706068795507536773995909817899686876168650104840387364886193336353028 (-541761645074247674531364813/152530100000000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2551513769940203121345031642041941419389812306700121338120998541688713710410018746357296666299528144085090029010932726708292149237029246946379175079713484706789300122571688719771497022770163846343768002022679107575598729628422853933623255103308036 (-54273314299778428871896029/15253010000000000000000000:ℚ) true)))
  (.split 1 false
  (.split 2 false
  (.split 1 false
  (.split 1 false
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1336453255089156571839348242336927493562282060129792921035100793402961989935878009570458259438253708209290383217421153849568356425801176891285291963307290549946396461434635492573577032396493369878831676940686200697197623673096942572248324800675970 (-135361270442884394519875431/38132525000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1155879543253994118096223241707185241569017122470713549034493799567830226042579955484418227323594924336935996581132147349195042747585382212417738717935745697106046283705941418908485627476818609713298061620870811101809874152496447047530800551436554 (-2695626168429525741526219179/762650500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1811425925164837822195296592450181949236598792503232339386257044050235460932518433734948331088143856992769262201337126068369613893847808299557548219836474452415636684839213727125186767973096734920866296520785853372189556094859435699293099987435780 (-888978367437967586079/250000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1799305063788675993686325464462887958380589464333256179184930418273294751346447133874041625416269922141238926819315024558445175699834673340862575507133499139473027752655864132373040920761071885205305238782961874888261957819737521149903661836402948 (-2711055621507733330472372733/762650500000000000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2002023694353265140345367998893677911408954839610784943073784550811607452405411629197372450622052928306210512347050500426311041721141099475342844633791910436911533837143800662752120143533323060224260154968866904895725946059410702449752113312301316 (-1356718911112076415980437569/381325250000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1949085103564857599074951762205529627877743961658267798507990194158566190365033487420021323404001695184657627719667818444000497302371274042915199052789848306468285174482587702896522327076089176133345485674774981150084563459988894047847806650941700 (-169618201324167925466102577/47665656250000000000000000:ℚ) true))))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1146299377705279801804984585470117117596301305857746110445637036943346644404279530739380073173795778016697640334635350450160223660770484917211937932221684160457533226046025216297339383849379807016415347262071018245708394367921626412757528947327236 (-678551753266286737485686841/190662625000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 2 false
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2447557836068791988440257897322969104090106004094026221873042634224484577930397553735128928329641730666855948482976497688119455061770421768415729058651761774688146387191840290972887692596858055598702784573900801322189005295189863584868817800397060 (-889412705540445592983/250000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2322697182058606674223780008337991907879120593260988938061836774140963660721532161386314346337168569028305613322210267495309065451415883461809692270392134177145775768386976517764406615024891194807400775598673517622776525986928924611469575448400132 (-2712609862723233304534875999/762650500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2263746282287839689959657475638634469047964106332850927859896347720741648711218521431024229532321538318574821751174902001171671041377896305455560198533573457481637852960454599598006922395998753621391252621366288249299663729291720094947735392616708 (-111182187454396947753/31250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2309642303770145497929719580646389720408772126478136201678818781474610804674648908938234960592764209474350694778430352737682932655446269758382467386875383242485074240109826512873366723321690065674251850716688060423950864866074453178014596195250436 (-2714178588815769567739299717/762650500000000000000000000:ℚ) true))))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1130609279275399357621146061042959721523974868803841168009425023203316824947854962662988860183796586210153527738693323565447195579242076434974479710992808305123772350990313917200357804437560227456607328087143542261669624463392874580631990438125696 (-22219712150145826599/6250000000000000000:ℚ) true)))))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2897038765108367815092540251858368686899425473672133201468566447701495146948150598128829329616748571634294149741344458478765166765757314315079058306892994812433285759555620307581349566506890831699491513679797085719276047296629149476970272792166530 (-44398679646171668421/12500000000000000000:ℚ) true))
  (.split 2 false
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3043316039599708033748961527177048837166377994810675046997518727088319800876506252122789602747108569345187695077496350967756990197361018617956831553519516004678780225592401807748575450694916669928863586262914334379368091640961407169325347390652546 (-2681685275399198453992837263/762650500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2876906649048140805410176830214860170535463337432717847022918413471029098450268011464253110239687291801525359240168359268812553105392417613689000662162095436464818840916386569431729121564228591300162170829003992819231406396355267287161902739357826 (-44307785723323896531/12500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2540985860746352888861730419977866881674469193222423461489489518097945093806309298551759725134152934357742912265886996624439015087808679224421309713114025578702346156392343645119711549343478845212219981931045426792070699593691916465974379213336704 (-1084096584599855051156673/305060200000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2270541874590611082613242480919119227855454669522637592754213672428599096593785816393544795463165792333797321419633162919850907732232955660791644625916931347581165177750716482061112396336977136814512942699444541786000538604633873424546641003307138 (-220930780013648446569/62500000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2133431140377695245648736170365960833929927447429851152215043130606098087183108874399013286167123980032180032296900365088414205354731171226263474538046417310772267611547042621306089089364316335276943075294974097028344274957597535718002067081351428 (-1777122368649126670479/500000000000000000000:ℚ) true)))))

private theorem localReplay446_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay446_model.capPower j) (localReplay446_model.caps j) (3:ℚ) := by
  decide +kernel

private def localReplay446_directCaps : Array ℕ := #[1252991550117068524267, 102703122376629896593446, 143298066733498126955185, 883338129543746980658, 3691404793480391231456, 64128891417369086769617, 78125502649859743025039, 219434058799085352357, 170046763478313105175247, 1099566361323481025, 3873329696567149905, 1003440777663065369826, 269351982166067837614118, 55472577589878466834026, 211221244394344701296, 168221455452686215023558, 377765564255034747023, 125075494065962959182728, 124641743277975203408809, 40318574752193016149320, 45412993625019685451332, 1987441508604079762662, 191655385194181888660, 144834749004401161842493, 2205683209035251643812, 24054720253000992716, 36282866697948528166911, 58346663366520540935604, 4896944438690531376997, 3916479982967301807, 107632962632120579552403, 708488550913490181375, 1421706726090873283596984, 148986544211113602793403, 79690500111116573100689, 5355772957364141310902, 411174044335268052593315, 1934820967245619325582, 2129608174017979690821, 172728404547055077419736, 77150218991327813165102, 129990415969192375885339, 3569452303128642854218, 38412814594289952235862, 2756869543162092137376, 872959763176861349020, 77152379985747051888772, 141856823866265812279837, 1425500063636205487030, 1763702456155704489580, 3841498437265795395063, 123807350584481137188448, 2557576213986234578516, 161840141719770025443717, 2651632128329095326067, 66417725335329257526673, 1840894160814862801055, 636953128167504243649, 61087390841005416694241, 1777282563847167800227, 1688745409597127728449, 121409238561355980394413, 1469384213648881745020, 3126831316641337753752, 52458618493845720638064, 2692237452136861484262, 118382224943204852391154, 25609778832310130310582, 14222784370885449423856, 13710367831120152595356, 19324627177248080499807, 154461948238668220561504, 13817947135546586335129, 51506346156349550306317, 748732494280509074330, 7643820644069290951881, 4991668109258723908199, 41419179568676285750228, 8274541778677263660265, 7170361158105987443471, 2529209009290325887100, 90226927718640828532943, 9855659447262196092780, 83183279922073206637672, 11470943419117170403535, 2284897939727699585207, 64161192087484958681118, 9566389732800057615390, 8415179067381272393747, 82703591959404958825999, 6482625418854661120613, 87373104016190067595563, 7554824403829237184336, 4025268617265863353444, 80885416888125006909313, 10080767333926152525481, 75079105867436471697339, 7363768900679991532601, 4099990739444361366768, 7351784118131960555050, 9383073459312483384170, 120519669072331401311390, 3471032344895810438298, 16853645503800762053090, 80739175519173997000429, 3350678413847680961, 670557638136483021853937, 218593942521232746766846, 95934080938348771344970, 414229316452914410022136, 82211091565227120954592, 145225948154270298281423, 228731312612880531145552, 103753409770801996648849, 238145885884585831663527, 7989511886959769402973, 42252234988622988414975, 219883469614359378127525, 9643485838534484172092, 239493379890465880670941, 271150028567378290295084, 114703013588297071508090, 275091613919513002024757, 203406185924072883805488, 275256913436575138520117, 103349366606218017134704, 15718931888947133792149, 110440356391809638550665, 203071892672798299898265, 196791400144510437159818, 13303543298628796972824, 68824047405037294905011, 11965397804270764247935, 304402751530432222513455, 16026767271370438890035, 89902895331357162568977, 199375174895365937361917, 24034414428671734751840, 107486624236895280035905, 214728684989240636043992, 41871893818027797697329, 26969302279640854515159, 279015779697569875446683, 91119246163127060977042, 201102360109023256667084, 271437173907201141136452]

private def localReplay446_directCoeff (j : Fin 146) (i : Fin 3) : ℤ :=
  let code := localReplay446_supportWords[j.val/16]! >>> (86*(j.val%16))
  (((code >>> (2+28*i.val)) % (2^28)):ℤ)-100000000

private def localReplay446_directUpper (j : Fin 146) (i : Fin 3) : ℕ :=
  (localReplay446_directCaps[j.val]! >>> (27*i.val)) % (2^27)

private abbrev localReplay446_directValid (j : Fin 146) : Prop :=
  (∀ i : Fin 3, (localReplay446_directCoeff j i).natAbs≤100000000 ∧
    (localReplay446_directCoeff j i).natAbs^31≤(100000000:ℕ)^10*(localReplay446_directUpper j i)^21) ∧
  localReplay446_directUpper j 0 + localReplay446_directUpper j 1 + localReplay446_directUpper j 2≤100000000

private def localReplay446_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤146) (j : Fin n) :
    Fin 146 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay446_supportThrough32 : ∀ j : Fin 32,localReplay446_directValid (localReplay446_supportIndex 0 (by decide) j) := by
  decide +kernel

private theorem localReplay446_supportThrough64 : ∀ j : Fin 32,localReplay446_directValid (localReplay446_supportIndex 32 (by decide) j) := by
  decide +kernel

private theorem localReplay446_supportThrough96 : ∀ j : Fin 32,localReplay446_directValid (localReplay446_supportIndex 64 (by decide) j) := by
  decide +kernel

private theorem localReplay446_supportThrough128 : ∀ j : Fin 32,localReplay446_directValid (localReplay446_supportIndex 96 (by decide) j) := by
  decide +kernel

private theorem localReplay446_supportThrough146 : ∀ j : Fin 18,localReplay446_directValid (localReplay446_supportIndex 128 (by decide) j) := by
  decide +kernel

private theorem localReplay446_support_checked : ∀ j,localReplay446_directValid j := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay446_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay446_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h64 : j.val<64
  · let offset : Fin 32 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay446_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay446_supportThrough64 offset
    rwa [atIndex] at valid
  by_cases h96 : j.val<96
  · let offset : Fin 32 := ⟨j.val-64,by omega⟩
    have atIndex : localReplay446_supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := localReplay446_supportThrough96 offset
    rwa [atIndex] at valid
  by_cases h128 : j.val<128
  · let offset : Fin 32 := ⟨j.val-96,by omega⟩
    have atIndex : localReplay446_supportIndex 96 (by decide) offset=j := by
      apply Fin.ext
      change 96+(j.val-96)=j.val
      omega
    have valid := localReplay446_supportThrough128 offset
    rwa [atIndex] at valid
  by_cases h146 : j.val<146
  · let offset : Fin 18 := ⟨j.val-128,by omega⟩
    have atIndex : localReplay446_supportIndex 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := localReplay446_supportThrough146 offset
    rwa [atIndex] at valid
  omega

private def localReplay446_packedTree0 : ScopedClippedTree 146 22 :=
  .split 1 false
  (.split 1 false
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1656703506206528852748136465975856338408124615065238348040087379613553720518250095539600982489708872806618023475413289594458051914127063933802647682668643851777287236435640308722168528257716523448726981840417159164304658423603580998599211589890177 (-536830371608804948762436603/152530100000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1357794912501803882798974230418117493237621620519162567580152457741937276980940527421433216110165366171333711840844837129615728046156658203635307999191191603124912937835942124386677623970525706384784524491360471328426819291160106760798631564804355 (-1772386079409361825281/500000000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1893174974657071751315368201866353646872076999841824308474523727556065429851374313059594368144085499245424271393337432342224662908988406852095887326979551492357174997382791074846706068795507536773995909817899686876168650104840387364886193336353028 (-541761645074247674531364813/152530100000000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2551513769940203121345031642041941419389812306700121338120998541688713710410018746357296666299528144085090029010932726708292149237029246946379175079713484706789300122571688719771497022770163846343768002022679107575598729628422853933623255103308036 (-54273314299778428871896029/15253010000000000000000000:ℚ) true))

private theorem localReplay446_packedTree0OK : localReplay446_packedTree0.check localReplay446_model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false)=true := by
  decide +kernel

private def localReplay446_packedTree1 : ScopedClippedTree 146 22 :=
  .split 1 false
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1336453255089156571839348242336927493562282060129792921035100793402961989935878009570458259438253708209290383217421153849568356425801176891285291963307290549946396461434635492573577032396493369878831676940686200697197623673096942572248324800675970 (-135361270442884394519875431/38132525000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1155879543253994118096223241707185241569017122470713549034493799567830226042579955484418227323594924336935996581132147349195042747585382212417738717935745697106046283705941418908485627476818609713298061620870811101809874152496447047530800551436554 (-2695626168429525741526219179/762650500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1811425925164837822195296592450181949236598792503232339386257044050235460932518433734948331088143856992769262201337126068369613893847808299557548219836474452415636684839213727125186767973096734920866296520785853372189556094859435699293099987435780 (-888978367437967586079/250000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1799305063788675993686325464462887958380589464333256179184930418273294751346447133874041625416269922141238926819315024558445175699834673340862575507133499139473027752655864132373040920761071885205305238782961874888261957819737521149903661836402948 (-2711055621507733330472372733/762650500000000000000000000:ℚ) true)))

private theorem localReplay446_packedTree1OK : localReplay446_packedTree1.check localReplay446_model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 1 false false).bisect 2 false false).bisect 1 false false)=true := by
  decide +kernel

private def localReplay446_packedTree2 : ScopedClippedTree 146 22 :=
  .split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2002023694353265140345367998893677911408954839610784943073784550811607452405411629197372450622052928306210512347050500426311041721141099475342844633791910436911533837143800662752120143533323060224260154968866904895725946059410702449752113312301316 (-1356718911112076415980437569/381325250000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1949085103564857599074951762205529627877743961658267798507990194158566190365033487420021323404001695184657627719667818444000497302371274042915199052789848306468285174482587702896522327076089176133345485674774981150084563459988894047847806650941700 (-169618201324167925466102577/47665656250000000000000000:ℚ) true))

private theorem localReplay446_packedTree2OK : localReplay446_packedTree2.check localReplay446_model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 1 false false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def localReplay446_packedTree3 : ScopedClippedTree 146 22 :=
  .split 1 false localReplay446_packedTree1 localReplay446_packedTree2

private theorem localReplay446_packedTree3OK : localReplay446_packedTree3.check localReplay446_model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay446_packedTree1OK,localReplay446_packedTree2OK⟩

private def localReplay446_packedTree4 : ScopedClippedTree 146 22 :=
  .leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1146299377705279801804984585470117117596301305857746110445637036943346644404279530739380073173795778016697640334635350450160223660770484917211937932221684160457533226046025216297339383849379807016415347262071018245708394367921626412757528947327236 (-678551753266286737485686841/190662625000000000000000000:ℚ) true)

private theorem localReplay446_packedTree4OK : localReplay446_packedTree4.check localReplay446_model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def localReplay446_packedTree5 : ScopedClippedTree 146 22 :=
  .split 2 false localReplay446_packedTree3 localReplay446_packedTree4

private theorem localReplay446_packedTree5OK : localReplay446_packedTree5.check localReplay446_model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay446_packedTree3OK,localReplay446_packedTree4OK⟩

private def localReplay446_packedTree6 : ScopedClippedTree 146 22 :=
  .split 2 false
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2447557836068791988440257897322969104090106004094026221873042634224484577930397553735128928329641730666855948482976497688119455061770421768415729058651761774688146387191840290972887692596858055598702784573900801322189005295189863584868817800397060 (-889412705540445592983/250000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2322697182058606674223780008337991907879120593260988938061836774140963660721532161386314346337168569028305613322210267495309065451415883461809692270392134177145775768386976517764406615024891194807400775598673517622776525986928924611469575448400132 (-2712609862723233304534875999/762650500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2263746282287839689959657475638634469047964106332850927859896347720741648711218521431024229532321538318574821751174902001171671041377896305455560198533573457481637852960454599598006922395998753621391252621366288249299663729291720094947735392616708 (-111182187454396947753/31250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2309642303770145497929719580646389720408772126478136201678818781474610804674648908938234960592764209474350694778430352737682932655446269758382467386875383242485074240109826512873366723321690065674251850716688060423950864866074453178014596195250436 (-2714178588815769567739299717/762650500000000000000000000:ℚ) true)))

private theorem localReplay446_packedTree6OK : localReplay446_packedTree6.check localReplay446_model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def localReplay446_packedTree7 : ScopedClippedTree 146 22 :=
  .leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1130609279275399357621146061042959721523974868803841168009425023203316824947854962662988860183796586210153527738693323565447195579242076434974479710992808305123772350990313917200357804437560227456607328087143542261669624463392874580631990438125696 (-22219712150145826599/6250000000000000000:ℚ) true)

private theorem localReplay446_packedTree7OK : localReplay446_packedTree7.check localReplay446_model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 2 false true)=true := by
  decide +kernel

private def localReplay446_packedTree8 : ScopedClippedTree 146 22 :=
  .split 2 false localReplay446_packedTree6 localReplay446_packedTree7

private theorem localReplay446_packedTree8OK : localReplay446_packedTree8.check localReplay446_model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay446_packedTree6OK,localReplay446_packedTree7OK⟩

private def localReplay446_packedTree9 : ScopedClippedTree 146 22 :=
  .split 1 false localReplay446_packedTree5 localReplay446_packedTree8

private theorem localReplay446_packedTree9OK : localReplay446_packedTree9.check localReplay446_model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay446_packedTree5OK,localReplay446_packedTree8OK⟩

private def localReplay446_packedTree10 : ScopedClippedTree 146 22 :=
  .split 2 false localReplay446_packedTree0 localReplay446_packedTree9

private theorem localReplay446_packedTree10OK : localReplay446_packedTree10.check localReplay446_model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay446_packedTree0OK,localReplay446_packedTree9OK⟩

private def localReplay446_packedTree11 : ScopedClippedTree 146 22 :=
  .leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2897038765108367815092540251858368686899425473672133201468566447701495146948150598128829329616748571634294149741344458478765166765757314315079058306892994812433285759555620307581349566506890831699491513679797085719276047296629149476970272792166530 (-44398679646171668421/12500000000000000000:ℚ) true)

private theorem localReplay446_packedTree11OK : localReplay446_packedTree11.check localReplay446_model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 2 false false)=true := by
  decide +kernel

private def localReplay446_packedTree12 : ScopedClippedTree 146 22 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3043316039599708033748961527177048837166377994810675046997518727088319800876506252122789602747108569345187695077496350967756990197361018617956831553519516004678780225592401807748575450694916669928863586262914334379368091640961407169325347390652546 (-2681685275399198453992837263/762650500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2876906649048140805410176830214860170535463337432717847022918413471029098450268011464253110239687291801525359240168359268812553105392417613689000662162095436464818840916386569431729121564228591300162170829003992819231406396355267287161902739357826 (-44307785723323896531/12500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2540985860746352888861730419977866881674469193222423461489489518097945093806309298551759725134152934357742912265886996624439015087808679224421309713114025578702346156392343645119711549343478845212219981931045426792070699593691916465974379213336704 (-1084096584599855051156673/305060200000000000000000:ℚ) true)))

private theorem localReplay446_packedTree12OK : localReplay446_packedTree12.check localReplay446_model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 2 false true).bisect 2 false false)=true := by
  decide +kernel

private def localReplay446_packedTree13 : ScopedClippedTree 146 22 :=
  .split 1 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2270541874590611082613242480919119227855454669522637592754213672428599096593785816393544795463165792333797321419633162919850907732232955660791644625916931347581165177750716482061112396336977136814512942699444541786000538604633873424546641003307138 (-220930780013648446569/62500000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2133431140377695245648736170365960833929927447429851152215043130606098087183108874399013286167123980032180032296900365088414205354731171226263474538046417310772267611547042621306089089364316335276943075294974097028344274957597535718002067081351428 (-1777122368649126670479/500000000000000000000:ℚ) true))

private theorem localReplay446_packedTree13OK : localReplay446_packedTree13.check localReplay446_model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 2 false true).bisect 2 false true)=true := by
  decide +kernel

private def localReplay446_packedTree14 : ScopedClippedTree 146 22 :=
  .split 2 false localReplay446_packedTree12 localReplay446_packedTree13

private theorem localReplay446_packedTree14OK : localReplay446_packedTree14.check localReplay446_model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay446_packedTree12OK,localReplay446_packedTree13OK⟩

private def localReplay446_packedTree15 : ScopedClippedTree 146 22 :=
  .split 2 false localReplay446_packedTree11 localReplay446_packedTree14

private theorem localReplay446_packedTree15OK : localReplay446_packedTree15.check localReplay446_model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay446_packedTree11OK,localReplay446_packedTree14OK⟩

private def localReplay446_packedTree16 : ScopedClippedTree 146 22 :=
  .split 1 true localReplay446_packedTree10 localReplay446_packedTree15

private theorem localReplay446_packedTree16OK : localReplay446_packedTree16.check localReplay446_model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay446_packedTree10OK,localReplay446_packedTree15OK⟩

private theorem localReplay446_tree_checked : localReplay446_tree.check localReplay446_model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true false)=true := by
  rw [show localReplay446_tree=localReplay446_packedTree16 from rfl]
  exact localReplay446_packedTree16OK

private theorem localReplay446_scoped_sound_of_rows {n ns nc : ℕ} {M : ClippedChartReplay n ns nc 0}
    {p : ℝ} {a : ℚ} {X : Matrix3} (base : ClippedRowsHold M p a X) {R : RatioRanges}
    (hR : R.Contains X M.core.orders M.core.signs) (localReplay446_tree : ScopedClippedTree ns nc)
    (banks : localReplay446_tree.BanksSound M p X R) (checking : localReplay446_tree.check M R=true) : False := by
  induction localReplay446_tree generalizing R with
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

private theorem localReplay446_numeric300Collision46ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTfakGrouped4Support16 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay446_model.core.parameters p X localReplay446_model.core.orders localReplay446_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay446_model.core.signs i (localReplay446_model.core.orders i 0))
    (bank : localReplay446_tree.BanksSound localReplay446_model p X ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true false))
    (ranges : ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true false).Contains X localReplay446_model.core.orders localReplay446_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(3 : ℝ) by norm_num).trans_le hL
  have hCore : ClippedRowsHold localReplay446_model p (3:ℚ) X := by
    refine ⟨chart,by norm_num,(by simpa using hL),localReplay446_cap_checked,mainPos,fun j => Fin.elim0 j,?_,?_⟩
    · simp only [localReplay446_model,asRow,Row.eval]
      simp
    · intro j
      apply lpSupportRow_of_norm_support
      intro x
      have h := localReplay446_support_checked j
      have power (i : Fin 3) :
          (localReplay446_directCoeff j i).natAbs^31 * (100000000:ℕ)^21 ≤
            (localReplay446_directUpper j i)^21 * (100000000:ℕ)^31 := by
        have H := Nat.mul_le_mul_right ((100000000:ℕ)^21) (h.1 i).2
        convert H using 1
        rw [show (31:ℕ)=10+21 from rfl,pow_add]
        ac_rfl
      have bound := integer_support_interval (b := (31/10:ℝ)) (m := 31) (n := 21) (D := 100000000)
        (by norm_num) (by norm_num) pPositive (by norm_num) hU (by norm_num)
        (localReplay446_directCoeff j) (localReplay446_directUpper j) (fun i => (h.1 i).1) power h.2 x
      change (∑ i : Fin 3, (((localReplay446_directCoeff j i : ℚ)/100000000 : ℚ) : ℝ)*x i) ≤ lpNorm p x
      norm_num only [Nat.cast_ofNat] at bound
      simpa only [Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat] using bound
  exact localReplay446_scoped_sound_of_rows hCore ranges localReplay446_tree bank localReplay446_tree_checked

theorem exclude300Collision46ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTfakGrouped4Support16 {p : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
    (ordered : OrderedChart p (localReplay446_model.core.parameters.k:ℝ) (localReplay446_model.core.parameters.A:ℝ)
      (localReplay446_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay446_model.core.orders localReplay446_model.core.signs)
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
    (region : ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true false).Contains (pairOrbitRow P) localReplay446_model.core.orders localReplay446_model.core.signs) : False := by
  have hA : (localReplay446_model.core.parameters.A:ℝ)<3 := by
    change (((2525301/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<localReplay446_model.core.parameters.k := by
    change (1:ℝ)<(((27331/25000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<localReplay446_model.core.parameters.d := by
    change (0:ℝ)<(((693361/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay446_model.core.parameters.firstTail:ℝ)=(251984209979/200000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)=(251984209979/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay446_model.core.parameters.firstTail:ℝ)+(localReplay446_model.core.parameters.secondTail:ℝ)=(576899828123/400000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)+(((14586281633/80000000000:ℚ):ℚ):ℝ)=(576899828123/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (3 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(251984209979/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(3:ℚ)) ⟨251984209979, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(576899828123/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(3:ℚ)) ⟨576899828123, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay446_model.core.signs i (localReplay446_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply localReplay446_numeric300Collision46ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTfakGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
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
        · exact fun _ j => Fin.elim0 j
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
        · exact fun _ j => Fin.elim0 j
        · exact fun _ j => Fin.elim0 j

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

private def localReplay447_supportWords : Array ℕ := #[412589757937740544264782842398322802199295583018069104370590125289041607861676237316362502460912049371861013970074852603954776201332769530001379456705988545686535310306688217538754010781911659385340136834062176265441506518125382438976139832969389054333947459538961832837306388407467356301433796023530670955826329876124174738421017386499048150413359754809411322222629219898186091191633212857732182520934615196831511,
  424430648973835393586606167798919836361421100004206327330312604665255593774822515796367159473378831305524442250352508140077535116523778355915153849263462629909741525850809282426888442112785525935155476544979649971608801329625986250598233592342390792037100703617941461161308921733302425768654216779869778070196492224101163288800438393367821513700800076772793536482695826150322398821155359153361801461616279314653426,
  398379643222303831320499279162816324664545713510661982920162593977447343724914731796549557012051723098091108531668550691620336818513610865846098010334967217790382869032459170160782023865084177762302620496306168838224051438455820871044903998664498475319727000289538998367130041193087410655003085262240404500077357571087587356689396913643289649278241133397738806286361632379940993998706895065707358995848968227317405,
  565841801427106581709608160944602841197550765488618834179293731654806723692207600213557350234731281102620581908269449463251672580610394342508408497916772085083834922696104741321006934266248764814841077874203597933978263622126737257566507492070217362574312019737566997087046860962883221640084533537510245219378115961952093812162537555189401622175554884390898250881119843817066434188636161325197741061401321906013326]

private def localReplay447_model : ClippedChartReplay 64 64 19 0 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![0,1,2],![1,0,2]],![![true,true,true],![true,true,false],![true,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (31/21:ℚ) localReplay447_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(9/16:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9114329709461/10000000000000:ℚ),(6430447029/25000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(5/8:ℚ)⟩,⟨(10772173450161/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(9/16:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1151302777819/1250000000000:ℚ),(75042114913/312500000000:ℚ),(361077389001/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(5/8:ℚ)⟩,⟨(8027777302747/10000000000000:ℚ),(792989072797/2500000000000:ℚ),(57920900091/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(5/8:ℚ)⟩,⟨(8191850494029/10000000000000:ℚ),(437512834219/1250000000000:ℚ),(103783952407/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(5/8:ℚ)⟩,⟨(217579036331/312500000000:ℚ),(1237555313777/2500000000000:ℚ),(117957191949/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(10772173450161/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(5/8:ℚ)⟩,⟨(3872140705719/5000000000000:ℚ),(2084234503131/5000000000000:ℚ),(117957191949/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(5/8:ℚ),(3/4:ℚ)⟩,⟨(6941018691669/10000000000000:ℚ),(139589012333/312500000000:ℚ),(336891050173/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(5/8:ℚ),(3/4:ℚ)⟩,⟨(7192673491109/10000000000000:ℚ),(145880382319/312500000000:ℚ),(261394610341/1250000000000:ℚ)⟩⟩,⟨⟨(9/16:ℚ),(5/8:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8813962859141/10000000000000:ℚ),(38827054041/125000000000:ℚ),(361077389001/5000000000000:ℚ)⟩⟩,⟨⟨(9/16:ℚ),(5/8:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8937065861941/10000000000000:ℚ),(7272998797/25000000000:ℚ),(348767088721/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(5/8:ℚ)⟩,⟨(8191850494029/10000000000000:ℚ),(139589012333/312500000000:ℚ),(86724689701/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(51814396473/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9434026652953/10000000000000:ℚ),(617787743521/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9703209677687/10000000000000:ℚ),(348604718787/2500000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5781194206019/10000000000000:ℚ),(145880382319/312500000000:ℚ),(15520036183/39062500000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1779785156251/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1779785156251/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1779785156251/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1779785156251/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩],![⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩],![⟨(1779785156251/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1779785156251/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1779785156251/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1779785156251/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def localReplay447_tree : ScopedClippedTree 64 19 :=
  .split 2 true
  (.split 1 false
  (.split 2 true
  (.split 0 true
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1124865357873964271363220714038883226401616544007432465605379298569260793273360620976931709781021712559805663262255698311519816558428802586173967533661130612911416401489480679157588502731009671588087556201292685891573749044244694970099996447080704 (-2709874338588250049688952677/762650500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1176678773320685940077363783612767873894241056346383835873795600230087569662002536969052536684382656106153551835353121643561916108148244660582944091228202963494199184210566346086364733017695847770580478460242142875299746586906013629507710942576896 (-222377362349501984967/62500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1193589795611999344537139518389529300427255606307899039936805123873523784475556952445424518799366371768518883412894161141287450417148525202191926431183549337463018043047401018117259941523784180539911283566137092460637316653119902942788351385534720 (-887474045728530410979/250000000000000000000:ℚ) true))))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1329813319248302004941528132291763763282029091856601656559620892111146492372307020061381025112667292388626204615637118090105870979507657579373784431844779306102518646203819496264853581523445590338898948963903768068231222861409022122693501565378690 (-26899828094824832367/7812500000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1189341462963381882661604133581527748469349186460530975221786966789122954222037217847009222039729830902887148229044521901436267303449127858464382901967991436164045656124376222359021746913138139075569686621036451450533482566092788486965741285671177 (-177965332275650831397/50000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1397144584767699280260357405804711675893390380871967957157776539198136268690598542300158081134742759421896503481313981594118903084625411016278973462648706716538858183822549235937834087993352335294939148939663117808033991227628859452894480289366272 (-1353270735822213199741498641/381325250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1329647634717803778258539747665441045846565583652274141539989830954961191595654841820849710041570394818815210930909268660329821284829558292331225676901483453586494148624249825815874523052078531567935789107757689723320874206395394523305775400354048 (-84788632933170287613081489/23832828125000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1247164426417737106334942995526364853053444976422712992614540777639703173181041633695302331900076843610276183501236269702781479444106778280361137873575313372031740570528432613427107865896027837074698914386529687600713344578391005890129452914835712 (-177406838392028802123/50000000000000000000:ℚ) true))))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1297407290043133724794046935427851524316313493419111175389994956721446578937378234039143325356944321696308845768089590114374253614073210018295943207651861574180911433191549109956865701341169135260677926539848877633514295073514371267703331831742594 (-1727988359400502520091/500000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1014556056500724538796004314697221401964797165396681430566903523856119227767176180337368553071594835197926198572391416605670082887728193069029441006357587704193851676658369537294646797340274893089522540571295938770004130407660778047777412296532096 (-1355332643187599554137314409/381325250000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1029479567693206086546065609678564706566450956613546446913725356175572133194515012483999154133075766683760364785703635316340433665031820626160858831767644868080629020983407617800761990832205072441082912245904824862340737062929922832716062993010960 (-673840426252677090529693341/190662625000000000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1370682647631609158376516483586444109525550248232708582484016631907306864403012597702364671956054817409090772548923653746596978250327922203441485677654944015178107775996163037390078252299182370633916668026866914246576074571370153519471358348836994 (-430911641502039269481/125000000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1043456611540188739914446421939336693711141052911259270971853655801534939294469724905807334424994915421042760571798307158615151553033143367348805323491374345631501001733112422879371247992990410414910609043019017197378606040705700261780308047560969 (-542882832614592186018207747/152530100000000000000000000:ℚ) true))
  (.split 0 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1351692533230738269141457069074208753359267537738316720800214383948575197176469244099196078984857448944369715324636373580693116244971511067405822194576127238586728551008171757308090795029605820429796947111124911609234845465570744105517715449987202 (-270052944304288549015472811/76265050000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 694203284661446634468329739669060059264689217553717033386276982778525347952757617432943695726817307182801365722090666767647254625655131441418850632867974050844354846098732398996976404141109842747650202641100410476697037894434395387197536045236496 (-2684079106736150147008031121/762650500000000000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 574029437342702551569285821816326827177173979219837208492714803424119435647801791363888814987036122882884699375888086644540058310186816712761480533640437675359484256409380357615549418595490766237205031439758264198078144417199874212458699949060226 (-108877306886531698119/31250000000000000000:ℚ) true))))

private theorem localReplay447_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay447_model.capPower j) (localReplay447_model.caps j) (3:ℚ) := by
  decide +kernel

private def localReplay447_directCaps : Array ℕ := #[811532322881395863980, 411174044335268052593315, 8204407683141471440338, 2737992911897650246562, 381749091063108005033322, 28979924628356641, 5131779798569117571410, 346893877202608386204827, 10137602762164031794936, 1886402470030626835190, 68824047405037294905011, 14222784370885449423856, 16933684699326698166284, 8688832849908498453048, 901807413953818787088, 348191706481485169044730, 8894411106390752772966, 624874363605334882319841, 94012948848783365160593, 9383073459312483384170, 633397385102159539, 15517304063563344365731, 14667829695899859359399, 407188356711487893758693, 25870861039382577759025, 23137477273288553150844, 423042936827800629485853, 19258941245957469467209, 46629518364035132102591, 10108169750198403154797, 4430608176177692107907, 318455970791596611814821, 3189800052848585225288, 7125937688011770055325, 248785181756533052673, 13841723384364335233012, 312664088383307147354561, 3373876874620468141, 313415018579129737391837, 170046763478313105175247, 568720746875876208617683, 38742488410560265466648, 15927358384570999792401, 21976523779617411999024, 372070205876982798754654, 42051317293015404250, 13262797154651175045636, 384987898660743038890895, 17142357510018558260095, 6905294367215635182, 532715548641534691800467, 148030242839229999935471, 26632596634458270179858, 33588332410205348912797, 26194882920017614341800, 551427176291178691723102, 428125457559497985830621, 43444442181499291230901, 35321445877758901771479, 501497496935164440558248, 78757460423479869612870, 31232429663238986704314, 912055327787722353278954, 42489951630610907139914]

private def localReplay447_directCoeff (j : Fin 64) (i : Fin 3) : ℤ :=
  let code := localReplay447_supportWords[j.val/16]! >>> (86*(j.val%16))
  (((code >>> (2+28*i.val)) % (2^28)):ℤ)-100000000

private def localReplay447_directUpper (j : Fin 64) (i : Fin 3) : ℕ :=
  (localReplay447_directCaps[j.val]! >>> (27*i.val)) % (2^27)

private abbrev localReplay447_directValid (j : Fin 64) : Prop :=
  (∀ i : Fin 3, (localReplay447_directCoeff j i).natAbs≤100000000 ∧
    (localReplay447_directCoeff j i).natAbs^31≤(100000000:ℕ)^10*(localReplay447_directUpper j i)^21) ∧
  localReplay447_directUpper j 0 + localReplay447_directUpper j 1 + localReplay447_directUpper j 2≤100000000

private def localReplay447_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤64) (j : Fin n) :
    Fin 64 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay447_supportThrough32 : ∀ j : Fin 32,localReplay447_directValid (localReplay447_supportIndex 0 (by decide) j) := by
  decide +kernel

private theorem localReplay447_supportThrough64 : ∀ j : Fin 32,localReplay447_directValid (localReplay447_supportIndex 32 (by decide) j) := by
  decide +kernel

private theorem localReplay447_support_checked : ∀ j,localReplay447_directValid j := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay447_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay447_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h64 : j.val<64
  · let offset : Fin 32 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay447_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay447_supportThrough64 offset
    rwa [atIndex] at valid
  omega

private def localReplay447_packedTree0 : ScopedClippedTree 64 19 :=
  .split 0 true
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1124865357873964271363220714038883226401616544007432465605379298569260793273360620976931709781021712559805663262255698311519816558428802586173967533661130612911416401489480679157588502731009671588087556201292685891573749044244694970099996447080704 (-2709874338588250049688952677/762650500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1176678773320685940077363783612767873894241056346383835873795600230087569662002536969052536684382656106153551835353121643561916108148244660582944091228202963494199184210566346086364733017695847770580478460242142875299746586906013629507710942576896 (-222377362349501984967/62500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1193589795611999344537139518389529300427255606307899039936805123873523784475556952445424518799366371768518883412894161141287450417148525202191926431183549337463018043047401018117259941523784180539911283566137092460637316653119902942788351385534720 (-887474045728530410979/250000000000000000000:ℚ) true))))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1329813319248302004941528132291763763282029091856601656559620892111146492372307020061381025112667292388626204615637118090105870979507657579373784431844779306102518646203819496264853581523445590338898948963903768068231222861409022122693501565378690 (-26899828094824832367/7812500000000000000:ℚ) true))

private theorem localReplay447_packedTree0OK : localReplay447_packedTree0.check localReplay447_model ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 1 false false).bisect 2 true false)=true := by
  decide +kernel

private def localReplay447_packedTree1 : ScopedClippedTree 64 19 :=
  .leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1189341462963381882661604133581527748469349186460530975221786966789122954222037217847009222039729830902887148229044521901436267303449127858464382901967991436164045656124376222359021746913138139075569686621036451450533482566092788486965741285671177 (-177965332275650831397/50000000000000000000:ℚ) true)

private theorem localReplay447_packedTree1OK : localReplay447_packedTree1.check localReplay447_model ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 1 false false).bisect 2 true true)=true := by
  decide +kernel

private def localReplay447_packedTree2 : ScopedClippedTree 64 19 :=
  .split 2 true localReplay447_packedTree0 localReplay447_packedTree1

private theorem localReplay447_packedTree2OK : localReplay447_packedTree2.check localReplay447_model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay447_packedTree0OK,localReplay447_packedTree1OK⟩

private def localReplay447_packedTree3 : ScopedClippedTree 64 19 :=
  .split 0 true
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1397144584767699280260357405804711675893390380871967957157776539198136268690598542300158081134742759421896503481313981594118903084625411016278973462648706716538858183822549235937834087993352335294939148939663117808033991227628859452894480289366272 (-1353270735822213199741498641/381325250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1329647634717803778258539747665441045846565583652274141539989830954961191595654841820849710041570394818815210930909268660329821284829558292331225676901483453586494148624249825815874523052078531567935789107757689723320874206395394523305775400354048 (-84788632933170287613081489/23832828125000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1247164426417737106334942995526364853053444976422712992614540777639703173181041633695302331900076843610276183501236269702781479444106778280361137873575313372031740570528432613427107865896027837074698914386529687600713344578391005890129452914835712 (-177406838392028802123/50000000000000000000:ℚ) true))))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1297407290043133724794046935427851524316313493419111175389994956721446578937378234039143325356944321696308845768089590114374253614073210018295943207651861574180911433191549109956865701341169135260677926539848877633514295073514371267703331831742594 (-1727988359400502520091/500000000000000000000:ℚ) true))

private theorem localReplay447_packedTree3OK : localReplay447_packedTree3.check localReplay447_model ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 1 false true).bisect 2 true false)=true := by
  decide +kernel

private def localReplay447_packedTree4 : ScopedClippedTree 64 19 :=
  .split 0 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1014556056500724538796004314697221401964797165396681430566903523856119227767176180337368553071594835197926198572391416605670082887728193069029441006357587704193851676658369537294646797340274893089522540571295938770004130407660778047777412296532096 (-1355332643187599554137314409/381325250000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1029479567693206086546065609678564706566450956613546446913725356175572133194515012483999154133075766683760364785703635316340433665031820626160858831767644868080629020983407617800761990832205072441082912245904824862340737062929922832716062993010960 (-673840426252677090529693341/190662625000000000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1370682647631609158376516483586444109525550248232708582484016631907306864403012597702364671956054817409090772548923653746596978250327922203441485677654944015178107775996163037390078252299182370633916668026866914246576074571370153519471358348836994 (-430911641502039269481/125000000000000000000:ℚ) true))

private theorem localReplay447_packedTree4OK : localReplay447_packedTree4.check localReplay447_model ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def localReplay447_packedTree5 : ScopedClippedTree 64 19 :=
  .split 2 true localReplay447_packedTree3 localReplay447_packedTree4

private theorem localReplay447_packedTree5OK : localReplay447_packedTree5.check localReplay447_model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay447_packedTree3OK,localReplay447_packedTree4OK⟩

private def localReplay447_packedTree6 : ScopedClippedTree 64 19 :=
  .split 1 false localReplay447_packedTree2 localReplay447_packedTree5

private theorem localReplay447_packedTree6OK : localReplay447_packedTree6.check localReplay447_model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay447_packedTree2OK,localReplay447_packedTree5OK⟩

private def localReplay447_packedTree7 : ScopedClippedTree 64 19 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1043456611540188739914446421939336693711141052911259270971853655801534939294469724905807334424994915421042760571798307158615151553033143367348805323491374345631501001733112422879371247992990410414910609043019017197378606040705700261780308047560969 (-542882832614592186018207747/152530100000000000000000000:ℚ) true))
  (.split 0 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1351692533230738269141457069074208753359267537738316720800214383948575197176469244099196078984857448944369715324636373580693116244971511067405822194576127238586728551008171757308090795029605820429796947111124911609234845465570744105517715449987202 (-270052944304288549015472811/76265050000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 694203284661446634468329739669060059264689217553717033386276982778525347952757617432943695726817307182801365722090666767647254625655131441418850632867974050844354846098732398996976404141109842747650202641100410476697037894434395387197536045236496 (-2684079106736150147008031121/762650500000000000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 574029437342702551569285821816326827177173979219837208492714803424119435647801791363888814987036122882884699375888086644540058310186816712761480533640437675359484256409380357615549418595490766237205031439758264198078144417199874212458699949060226 (-108877306886531698119/31250000000000000000:ℚ) true)))

private theorem localReplay447_packedTree7OK : localReplay447_packedTree7.check localReplay447_model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 1 false false).bisect 2 true true)=true := by
  decide +kernel

private def localReplay447_packedTree8 : ScopedClippedTree 64 19 :=
  .split 2 true localReplay447_packedTree6 localReplay447_packedTree7

private theorem localReplay447_packedTree8OK : localReplay447_packedTree8.check localReplay447_model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay447_packedTree6OK,localReplay447_packedTree7OK⟩

private theorem localReplay447_tree_checked : localReplay447_tree.check localReplay447_model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 1 false false)=true := by
  rw [show localReplay447_tree=localReplay447_packedTree8 from rfl]
  exact localReplay447_packedTree8OK

private theorem localReplay447_scoped_sound_of_rows {n ns nc : ℕ} {M : ClippedChartReplay n ns nc 0}
    {p : ℝ} {a : ℚ} {X : Matrix3} (base : ClippedRowsHold M p a X) {R : RatioRanges}
    (hR : R.Contains X M.core.orders M.core.signs) (localReplay447_tree : ScopedClippedTree ns nc)
    (banks : localReplay447_tree.BanksSound M p X R) (checking : localReplay447_tree.check M R=true) : False := by
  induction localReplay447_tree generalizing R with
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

private theorem localReplay447_numeric300Collision46ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTfalegeGrouped4Support16 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay447_model.core.parameters p X localReplay447_model.core.orders localReplay447_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay447_model.core.signs i (localReplay447_model.core.orders i 0))
    (bank : localReplay447_tree.BanksSound localReplay447_model p X (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 1 false false))
    (ranges : (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 1 false false).Contains X localReplay447_model.core.orders localReplay447_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(3 : ℝ) by norm_num).trans_le hL
  have hCore : ClippedRowsHold localReplay447_model p (3:ℚ) X := by
    refine ⟨chart,by norm_num,(by simpa using hL),localReplay447_cap_checked,mainPos,fun j => Fin.elim0 j,?_,?_⟩
    · simp only [localReplay447_model,asRow,Row.eval]
      simp
    · intro j
      apply lpSupportRow_of_norm_support
      intro x
      have h := localReplay447_support_checked j
      have power (i : Fin 3) :
          (localReplay447_directCoeff j i).natAbs^31 * (100000000:ℕ)^21 ≤
            (localReplay447_directUpper j i)^21 * (100000000:ℕ)^31 := by
        have H := Nat.mul_le_mul_right ((100000000:ℕ)^21) (h.1 i).2
        convert H using 1
        rw [show (31:ℕ)=10+21 from rfl,pow_add]
        ac_rfl
      have bound := integer_support_interval (b := (31/10:ℝ)) (m := 31) (n := 21) (D := 100000000)
        (by norm_num) (by norm_num) pPositive (by norm_num) hU (by norm_num)
        (localReplay447_directCoeff j) (localReplay447_directUpper j) (fun i => (h.1 i).1) power h.2 x
      change (∑ i : Fin 3, (((localReplay447_directCoeff j i : ℚ)/100000000 : ℚ) : ℝ)*x i) ≤ lpNorm p x
      norm_num only [Nat.cast_ofNat] at bound
      simpa only [Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat] using bound
  exact localReplay447_scoped_sound_of_rows hCore ranges localReplay447_tree bank localReplay447_tree_checked

theorem exclude300Collision46ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTfalegeGrouped4Support16 {p : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
    (ordered : OrderedChart p (localReplay447_model.core.parameters.k:ℝ) (localReplay447_model.core.parameters.A:ℝ)
      (localReplay447_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay447_model.core.orders localReplay447_model.core.signs)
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
    (region : (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 1 false false).Contains (pairOrbitRow P) localReplay447_model.core.orders localReplay447_model.core.signs) : False := by
  have hA : (localReplay447_model.core.parameters.A:ℝ)<3 := by
    change (((2525301/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<localReplay447_model.core.parameters.k := by
    change (1:ℝ)<(((27331/25000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<localReplay447_model.core.parameters.d := by
    change (0:ℝ)<(((693361/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay447_model.core.parameters.firstTail:ℝ)=(251984209979/200000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)=(251984209979/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay447_model.core.parameters.firstTail:ℝ)+(localReplay447_model.core.parameters.secondTail:ℝ)=(576899828123/400000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)+(((14586281633/80000000000:ℚ):ℚ):ℝ)=(576899828123/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (3 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(251984209979/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(3:ℚ)) ⟨251984209979, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(576899828123/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(3:ℚ)) ⟨576899828123, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay447_model.core.signs i (localReplay447_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply localReplay447_numeric300Collision46ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTfalegeGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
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
        · exact fun _ j => Fin.elim0 j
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
        · exact fun _ j => Fin.elim0 j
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
        · exact fun _ j => Fin.elim0 j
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
      · exact fun _ j => Fin.elim0 j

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

private def localReplay448_supportWords : Array ℕ := #[434874522674347246762734054783404998254127303006058179130456162324876543171260075490977609335116385611899269547080029652822789255676887155516682016001996679373713537061541785416274005687835972242788497087408934346573341467600254787011220098849883683058923859330969030120663629787936625082567083995629153557390451007818803910865563082296818112813195957649204062363807263389680273956650758988287156163399422876252466,
  650621690585059704559485859224854921493275944602291150851297461666212754497043679132906249297132068259928211266370626705771008281390364386669407118089123974366329634238891978858133707447002495313797252795667220235123263239353119841290571094999438992249215566565253099451205205567920499502310291600625714147722777651933617053942961177592938452271764138594817060901646221292432807690116824424259724778227598397389834,
  300340532640129740628221996731651890673539236906135975739229685676743654458445777567214901795818750681701725086410983526709086856571723849489505589931655770826439179063073017406624592285203382452675856171076709195838972388135156255829292935297070930652738535911696498329608250872575577220585185528223587434768919553303139047071096930362108138986246395732604909316535747522615211544110236154214549880831255270257469,
  421444541355307845742925734085905922866162557767170792764849020374117949806377297329754104958839709936953178396762627543406178424171454561598632998840357222095530193118032451537184806906587408214131081987387833504607488511893449442686830872245253347247982772232376437013273890819822844120567288761732416577837272208677120075183975484937900743580681883801629448114894881650869653837992074825453304844810893243451273,
  1331529139281227156256381799956491957440516545393439]

private def localReplay448_model : ClippedChartReplay 64 66 16 0 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![0,1,2],![1,0,2]],![![true,true,true],![true,true,false],![true,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (31/21:ℚ) localReplay448_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(5/8:ℚ),(11/16:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8475358623391/10000000000000:ℚ),(11399784689/31250000000:ℚ),(348767088721/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(5/8:ℚ)⟩,⟨(10772173450161/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(5/8:ℚ),(11/16:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8625986399129/10000000000000:ℚ),(107151129811/312500000000:ℚ),(335073654563/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(5/8:ℚ)⟩,⟨(8027777302747/10000000000000:ℚ),(792989072797/2500000000000:ℚ),(57920900091/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(5/8:ℚ)⟩,⟨(8191850494029/10000000000000:ℚ),(437512834219/1250000000000:ℚ),(103783952407/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(5/8:ℚ)⟩,⟨(217579036331/312500000000:ℚ),(1237555313777/2500000000000:ℚ),(117957191949/625000000000:ℚ)⟩⟩,⟨⟨(11/16:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4053172657281/5000000000000:ℚ),(261542358219/625000000000:ℚ),(335073654563/5000000000000:ℚ)⟩⟩,⟨⟨(11/16:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4141761126051/5000000000000:ℚ),(15423600839/39062500000:ℚ),(40038613721/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(5/8:ℚ)⟩,⟨(816626028767/1250000000000:ℚ),(645622715167/1250000000000:ℚ),(57920900091/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(51814396473/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(5/8:ℚ),(3/4:ℚ)⟩,⟨(6941018691669/10000000000000:ℚ),(139589012333/312500000000:ℚ),(336891050173/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(5/8:ℚ),(3/4:ℚ)⟩,⟨(7192673491109/10000000000000:ℚ),(145880382319/312500000000:ℚ),(261394610341/1250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9434026652953/10000000000000:ℚ),(617787743521/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(10772173450161/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5781194206019/10000000000000:ℚ),(145880382319/312500000000:ℚ),(15520036183/39062500000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2441406250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3249511718751/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(3249511718751/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2441406250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3249511718751/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(3249511718751/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩],![⟨(3249511718751/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(3249511718751/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(3249511718751/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(3249511718751/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩],![⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩],![⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def localReplay448_tree : ScopedClippedTree 66 16 :=
  .split 2 true
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1800285730755074276906602575438554310560028529779287806746058595705379889385917745271416471353311447591830213688656282589270369627576874712682448948720538109430094494279755283164571415426527565732938741548770097259656714072159077675940524095045888 (-2705513270766367731845246271/762650500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1789961847174710869278283256556300337476304504413410689496142240403585224688110387278637284124860592375369410568948905000444573218306112733926066297964148668681015201222391233579340043268963916118568590301904907053287180626865783862253577663545600 (-339086397271914814956405819/95331312500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1435895932972900099077708247536912017469043982712027482363453741668957341805299900889211324976266041187458359460789480307714864317124994475985320488687702156043508384396408891688476045943498158801590898888048773336469143710170908884282378430578944 (-2706081046659275241573140133/762650500000000000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1689700488190811934681338435112095666899027909740304556596043234722138811470496096011883949582809360353227889200774644583689856356850038049042671142699701945740563721055248739770501242962079399617094751266340387328817430320406312896112662496018688 (-168933699770582164090158369/47665656250000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1815605051116782096327223244164942386520694292334196121926377836548057580537013785456526825714472080624201321939370256911099806078652783156778647720139098832485288597706837333247290008875755370679369946866498004166947620801160873954525394183782656 (-542510245210779336473663553/152530100000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1799929955719376213866202812266398357105842039360889557302842774549925407770942391549146812498913499846208420074323827862778438068576865863273816396707499055692262281278709819873797371636236357854602212716621303476936674388330366887528505245827328 (-10552535767547149339249551/2979103515625000000000000:ℚ) true)))))
  (.split 1 false
  (.split 0 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1449331565304250562980621450942594387983468647783880599235255286140882559426760391469677247586394764036262913902164195090477972012535765082185803995151455768562748188203413107844826999019865841346207962777865958405237125967432849916785872720748672 (-1776851578263191040951/500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 866561585964397965717344947729399452922833842397778383068970460119019571012249246798383417764374716918857140891558785626389449480549206526813971441172502034340305957586502931906293818068478167644367013265382551768260690219910438441755044976918797 (-1346662452355220231056045161/381325250000000000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1128700429909330604189742594883301684623153025801453130521713753668120652750014330828862188229896190087143417510176251536745948981284136867061016211464377915664551641199737020398181555456620205704618781965069722974255991300456242135199984591351938 (-865027879945302439209/250000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1379445616755256957230080102267500392703949385027067922159607440659987844203057981836465619327863947346218559999702139490901001136812910141883237617612944091351074999324572868891213998289264220353146973125878073469843515112137685296896351198384256 (-169391354112161883745117617/47665656250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 983532051427565031196617091473735281068953567544846738831696960019291203457034614213133222349067087803174821804157036114744796243799381408539154139520688939021411256464501514311358528613462520229321148993922055454809087220740865989037160529789197 (-674481091795836916914905439/190662625000000000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 895520303801630057855974945239198443718705937560487741196562389352516313919648917613207668257419186754940199130211352269020018536903016621205528420968278874232026730415766232711523228474651479922141562960065163139964876517730347265525375902924930 (-1738623779029253068071/500000000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1762586392061317072180532633384811980806368799505272450460868402036374583470568376460586274143685977312793997185206505609571522815678566304486486444129651079647039809997936046545697718874099618630587516603682485931428399925869121189784451944415488 (-678645807961387856270139969/190662625000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2051758668863713730905111166169540699510331836129718083920787349719128613777768361959813104152683109645397026426582167563882032194847962105328402474645910263846174566012301030982057531711241204872714455098163925918296229479657614764952859576238336 (-1356248489582726340942146289/381325250000000000000000000:ℚ) true)))

private theorem localReplay448_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay448_model.capPower j) (localReplay448_model.caps j) (3:ℚ) := by
  decide +kernel

private def localReplay448_directCaps : Array ℕ := #[2205683209035251643812, 9383073459312483384170, 633397385102159539, 13837892966319176160806, 8051502534333280355803, 225171471289715489184129, 283755824953390988623132, 18720292721835205017833, 10245061859592141545238, 78757460423479869612870, 4462094527752093409221, 68824047405037294905011, 88921308349480943893754, 67737870198452883584, 14453387294614284779238, 292949779244330032051466, 12548830003200837489746, 47731567317019827744280, 72104273190387154391753, 8577325607028377140706, 277581589050615161281076, 13428112902218240103718, 237733504611658618944479, 17218017983492497271507, 17969564300084211492197, 128871497147651741289907, 96033410750720661301807, 28472877501256075169528, 262800521734276615223198, 21087153919960043900629, 23048648274564043916100, 27613496857885490956230, 131492970400619450009604, 323616157959205360354204, 24077002930648731384881, 16512664212135700021597, 25836577481999232042025, 38752105700452642122375, 568720746875876208617683, 26468667265626213405436, 373608455527831876298592, 94012948848783365160593, 261726494562722037719900, 25311007680384072267139, 44662521767502430576828, 28329734803152746749626, 325194291281968234853784, 668922434103543346036830, 82397915891603896239182, 333325504389993400728290, 44643534592643144057551, 34277386913409359760509, 306373057340887323782794, 482115103070996113885678, 74077242303795632175605, 37261218822330234224858, 481184587378122134578799, 294602539515013708521230, 80394099229422171253075, 41318908626505108489795, 447946995530384316150878, 420641358969284165202120, 97569405074268166944277, 325873949798990803458641, 41182485226118749101828, 470814959229728335870264]

private def localReplay448_directCoeff (j : Fin 66) (i : Fin 3) : ℤ :=
  let code := localReplay448_supportWords[j.val/16]! >>> (86*(j.val%16))
  (((code >>> (2+28*i.val)) % (2^28)):ℤ)-100000000

private def localReplay448_directUpper (j : Fin 66) (i : Fin 3) : ℕ :=
  (localReplay448_directCaps[j.val]! >>> (27*i.val)) % (2^27)

private abbrev localReplay448_directValid (j : Fin 66) : Prop :=
  (∀ i : Fin 3, (localReplay448_directCoeff j i).natAbs≤100000000 ∧
    (localReplay448_directCoeff j i).natAbs^31≤(100000000:ℕ)^10*(localReplay448_directUpper j i)^21) ∧
  localReplay448_directUpper j 0 + localReplay448_directUpper j 1 + localReplay448_directUpper j 2≤100000000

private def localReplay448_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤66) (j : Fin n) :
    Fin 66 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay448_supportThrough32 : ∀ j : Fin 32,localReplay448_directValid (localReplay448_supportIndex 0 (by decide) j) := by
  decide +kernel

private theorem localReplay448_supportThrough64 : ∀ j : Fin 32,localReplay448_directValid (localReplay448_supportIndex 32 (by decide) j) := by
  decide +kernel

private theorem localReplay448_supportThrough66 : ∀ j : Fin 2,localReplay448_directValid (localReplay448_supportIndex 64 (by decide) j) := by
  decide +kernel

private theorem localReplay448_support_checked : ∀ j,localReplay448_directValid j := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay448_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay448_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h64 : j.val<64
  · let offset : Fin 32 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay448_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay448_supportThrough64 offset
    rwa [atIndex] at valid
  by_cases h66 : j.val<66
  · let offset : Fin 2 := ⟨j.val-64,by omega⟩
    have atIndex : localReplay448_supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := localReplay448_supportThrough66 offset
    rwa [atIndex] at valid
  omega

private def localReplay448_packedTree0 : ScopedClippedTree 66 16 :=
  .split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1800285730755074276906602575438554310560028529779287806746058595705379889385917745271416471353311447591830213688656282589270369627576874712682448948720538109430094494279755283164571415426527565732938741548770097259656714072159077675940524095045888 (-2705513270766367731845246271/762650500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1789961847174710869278283256556300337476304504413410689496142240403585224688110387278637284124860592375369410568948905000444573218306112733926066297964148668681015201222391233579340043268963916118568590301904907053287180626865783862253577663545600 (-339086397271914814956405819/95331312500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1435895932972900099077708247536912017469043982712027482363453741668957341805299900889211324976266041187458359460789480307714864317124994475985320488687702156043508384396408891688476045943498158801590898888048773336469143710170908884282378430578944 (-2706081046659275241573140133/762650500000000000000000000:ℚ) true)))

private theorem localReplay448_packedTree0OK : localReplay448_packedTree0.check localReplay448_model ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def localReplay448_packedTree1 : ScopedClippedTree 66 16 :=
  .split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1689700488190811934681338435112095666899027909740304556596043234722138811470496096011883949582809360353227889200774644583689856356850038049042671142699701945740563721055248739770501242962079399617094751266340387328817430320406312896112662496018688 (-168933699770582164090158369/47665656250000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1815605051116782096327223244164942386520694292334196121926377836548057580537013785456526825714472080624201321939370256911099806078652783156778647720139098832485288597706837333247290008875755370679369946866498004166947620801160873954525394183782656 (-542510245210779336473663553/152530100000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1799929955719376213866202812266398357105842039360889557302842774549925407770942391549146812498913499846208420074323827862778438068576865863273816396707499055692262281278709819873797371636236357854602212716621303476936674388330366887528505245827328 (-10552535767547149339249551/2979103515625000000000000:ℚ) true)))

private theorem localReplay448_packedTree1OK : localReplay448_packedTree1.check localReplay448_model ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 2 true false).bisect 1 false true)=true := by
  decide +kernel

private def localReplay448_packedTree2 : ScopedClippedTree 66 16 :=
  .split 1 false localReplay448_packedTree0 localReplay448_packedTree1

private theorem localReplay448_packedTree2OK : localReplay448_packedTree2.check localReplay448_model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay448_packedTree0OK,localReplay448_packedTree1OK⟩

private def localReplay448_packedTree3 : ScopedClippedTree 66 16 :=
  .split 0 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1449331565304250562980621450942594387983468647783880599235255286140882559426760391469677247586394764036262913902164195090477972012535765082185803995151455768562748188203413107844826999019865841346207962777865958405237125967432849916785872720748672 (-1776851578263191040951/500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 866561585964397965717344947729399452922833842397778383068970460119019571012249246798383417764374716918857140891558785626389449480549206526813971441172502034340305957586502931906293818068478167644367013265382551768260690219910438441755044976918797 (-1346662452355220231056045161/381325250000000000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1128700429909330604189742594883301684623153025801453130521713753668120652750014330828862188229896190087143417510176251536745948981284136867061016211464377915664551641199737020398181555456620205704618781965069722974255991300456242135199984591351938 (-865027879945302439209/250000000000000000000:ℚ) true))

private theorem localReplay448_packedTree3OK : localReplay448_packedTree3.check localReplay448_model ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def localReplay448_packedTree4 : ScopedClippedTree 66 16 :=
  .split 0 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1379445616755256957230080102267500392703949385027067922159607440659987844203057981836465619327863947346218559999702139490901001136812910141883237617612944091351074999324572868891213998289264220353146973125878073469843515112137685296896351198384256 (-169391354112161883745117617/47665656250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 983532051427565031196617091473735281068953567544846738831696960019291203457034614213133222349067087803174821804157036114744796243799381408539154139520688939021411256464501514311358528613462520229321148993922055454809087220740865989037160529789197 (-674481091795836916914905439/190662625000000000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 895520303801630057855974945239198443718705937560487741196562389352516313919648917613207668257419186754940199130211352269020018536903016621205528420968278874232026730415766232711523228474651479922141562960065163139964876517730347265525375902924930 (-1738623779029253068071/500000000000000000000:ℚ) true))

private theorem localReplay448_packedTree4OK : localReplay448_packedTree4.check localReplay448_model ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 2 true true).bisect 1 false true)=true := by
  decide +kernel

private def localReplay448_packedTree5 : ScopedClippedTree 66 16 :=
  .split 1 false localReplay448_packedTree3 localReplay448_packedTree4

private theorem localReplay448_packedTree5OK : localReplay448_packedTree5.check localReplay448_model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay448_packedTree3OK,localReplay448_packedTree4OK⟩

private def localReplay448_packedTree6 : ScopedClippedTree 66 16 :=
  .split 2 true localReplay448_packedTree2 localReplay448_packedTree5

private theorem localReplay448_packedTree6OK : localReplay448_packedTree6.check localReplay448_model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 1 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay448_packedTree2OK,localReplay448_packedTree5OK⟩

private def localReplay448_packedTree7 : ScopedClippedTree 66 16 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1762586392061317072180532633384811980806368799505272450460868402036374583470568376460586274143685977312793997185206505609571522815678566304486486444129651079647039809997936046545697718874099618630587516603682485931428399925869121189784451944415488 (-678645807961387856270139969/190662625000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2051758668863713730905111166169540699510331836129718083920787349719128613777768361959813104152683109645397026426582167563882032194847962105328402474645910263846174566012301030982057531711241204872714455098163925918296229479657614764952859576238336 (-1356248489582726340942146289/381325250000000000000000000:ℚ) true))

private theorem localReplay448_packedTree7OK : localReplay448_packedTree7.check localReplay448_model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def localReplay448_packedTree8 : ScopedClippedTree 66 16 :=
  .split 2 true localReplay448_packedTree6 localReplay448_packedTree7

private theorem localReplay448_packedTree8OK : localReplay448_packedTree8.check localReplay448_model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay448_packedTree6OK,localReplay448_packedTree7OK⟩

private theorem localReplay448_tree_checked : localReplay448_tree.check localReplay448_model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 1 false true)=true := by
  rw [show localReplay448_tree=localReplay448_packedTree8 from rfl]
  exact localReplay448_packedTree8OK

private theorem localReplay448_scoped_sound_of_rows {n ns nc : ℕ} {M : ClippedChartReplay n ns nc 0}
    {p : ℝ} {a : ℚ} {X : Matrix3} (base : ClippedRowsHold M p a X) {R : RatioRanges}
    (hR : R.Contains X M.core.orders M.core.signs) (localReplay448_tree : ScopedClippedTree ns nc)
    (banks : localReplay448_tree.BanksSound M p X R) (checking : localReplay448_tree.check M R=true) : False := by
  induction localReplay448_tree generalizing R with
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

private theorem localReplay448_numeric300Collision46ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTfalegfGrouped4Support16 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay448_model.core.parameters p X localReplay448_model.core.orders localReplay448_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay448_model.core.signs i (localReplay448_model.core.orders i 0))
    (bank : localReplay448_tree.BanksSound localReplay448_model p X (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 1 false true))
    (ranges : (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 1 false true).Contains X localReplay448_model.core.orders localReplay448_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(3 : ℝ) by norm_num).trans_le hL
  have hCore : ClippedRowsHold localReplay448_model p (3:ℚ) X := by
    refine ⟨chart,by norm_num,(by simpa using hL),localReplay448_cap_checked,mainPos,fun j => Fin.elim0 j,?_,?_⟩
    · simp only [localReplay448_model,asRow,Row.eval]
      simp
    · intro j
      apply lpSupportRow_of_norm_support
      intro x
      have h := localReplay448_support_checked j
      have power (i : Fin 3) :
          (localReplay448_directCoeff j i).natAbs^31 * (100000000:ℕ)^21 ≤
            (localReplay448_directUpper j i)^21 * (100000000:ℕ)^31 := by
        have H := Nat.mul_le_mul_right ((100000000:ℕ)^21) (h.1 i).2
        convert H using 1
        rw [show (31:ℕ)=10+21 from rfl,pow_add]
        ac_rfl
      have bound := integer_support_interval (b := (31/10:ℝ)) (m := 31) (n := 21) (D := 100000000)
        (by norm_num) (by norm_num) pPositive (by norm_num) hU (by norm_num)
        (localReplay448_directCoeff j) (localReplay448_directUpper j) (fun i => (h.1 i).1) power h.2 x
      change (∑ i : Fin 3, (((localReplay448_directCoeff j i : ℚ)/100000000 : ℚ) : ℝ)*x i) ≤ lpNorm p x
      norm_num only [Nat.cast_ofNat] at bound
      simpa only [Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat] using bound
  exact localReplay448_scoped_sound_of_rows hCore ranges localReplay448_tree bank localReplay448_tree_checked

theorem exclude300Collision46ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTfalegfGrouped4Support16 {p : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
    (ordered : OrderedChart p (localReplay448_model.core.parameters.k:ℝ) (localReplay448_model.core.parameters.A:ℝ)
      (localReplay448_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay448_model.core.orders localReplay448_model.core.signs)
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
    (region : (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 1 false true).Contains (pairOrbitRow P) localReplay448_model.core.orders localReplay448_model.core.signs) : False := by
  have hA : (localReplay448_model.core.parameters.A:ℝ)<3 := by
    change (((2525301/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<localReplay448_model.core.parameters.k := by
    change (1:ℝ)<(((27331/25000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<localReplay448_model.core.parameters.d := by
    change (0:ℝ)<(((693361/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay448_model.core.parameters.firstTail:ℝ)=(251984209979/200000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)=(251984209979/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay448_model.core.parameters.firstTail:ℝ)+(localReplay448_model.core.parameters.secondTail:ℝ)=(576899828123/400000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)+(((14586281633/80000000000:ℚ):ℚ):ℝ)=(576899828123/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (3 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(251984209979/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(3:ℚ)) ⟨251984209979, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(576899828123/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(3:ℚ)) ⟨576899828123, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay448_model.core.signs i (localReplay448_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply localReplay448_numeric300Collision46ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTfalegfGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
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
        · exact fun _ j => Fin.elim0 j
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
        · exact fun _ j => Fin.elim0 j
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
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay449_supportWords : Array ℕ := #[104354567233838980670040452089726103532283682876592640596513192848929829425143648668488225827521564140634553656657866940962595612575953144109796484250933425340603674127284203295639150258300878913818141644360182491763427547756226834974306509364504348479983792862451526803856661322416631059548356416702908774471557437426258774910323468866714815240140356433090158966]

private def localReplay449_model : ClippedChartReplay 64 14 4 0 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![0,1,2],![1,0,2]],![![true,true,true],![true,true,false],![true,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (31/21:ℚ) localReplay449_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7792179692861/10000000000000:ℚ),(792989072797/2500000000000:ℚ),(697007805853/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(942791009861/1250000000000:ℚ),(2084234503131/5000000000000:ℚ),(572805434071/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5781194206019/10000000000000:ℚ),(145880382319/312500000000:ℚ),(15520036183/39062500000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def localReplay449_tree : ScopedClippedTree 14 4 :=
  .split 2 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2464950856825263190515901688769147064036028537517072919954629529718915953097552646846729059532921904567518252334823176904765419896169767961417043582577130167884252428573573257876435922638101574560556465818003115552851640096087711255092060234842368 (-1357177004305091460026956503/381325250000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2016145142387810240662446110745480211316365561629614508540046287617888647410629165465787072113041933664184050233798134473327337212553339962941566489877094559974925130517047847846183815667361602542354726204849639802766351042322114574823956115489024 (-443015814929089024923/125000000000000000000:ℚ) true))

private theorem localReplay449_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay449_model.capPower j) (localReplay449_model.caps j) (3:ℚ) := by
  decide +kernel

private def localReplay449_directCaps : Array ℕ := #[2185651157204066867757, 62529170962326604536428, 159621517084996802245677, 134833993140037441172336, 359681883278651394196176, 147807890927617100665208, 370231385566971993121038, 35534865155820985211300, 1207955582505961820799, 624874363605334882319841, 7039270333909648263508, 203403837028766948087920, 19604810760262107, 4324449410731202302615]

private def localReplay449_directCoeff (j : Fin 14) (i : Fin 3) : ℤ :=
  let code := localReplay449_supportWords[j.val/16]! >>> (86*(j.val%16))
  (((code >>> (2+28*i.val)) % (2^28)):ℤ)-100000000

private def localReplay449_directUpper (j : Fin 14) (i : Fin 3) : ℕ :=
  (localReplay449_directCaps[j.val]! >>> (27*i.val)) % (2^27)

private abbrev localReplay449_directValid (j : Fin 14) : Prop :=
  (∀ i : Fin 3, (localReplay449_directCoeff j i).natAbs≤100000000 ∧
    (localReplay449_directCoeff j i).natAbs^31≤(100000000:ℕ)^10*(localReplay449_directUpper j i)^21) ∧
  localReplay449_directUpper j 0 + localReplay449_directUpper j 1 + localReplay449_directUpper j 2≤100000000

private theorem localReplay449_support_checked : ∀ j,localReplay449_directValid j := by
  decide +kernel

private def localReplay449_packedTree0 : ScopedClippedTree 14 4 :=
  .split 2 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2464950856825263190515901688769147064036028537517072919954629529718915953097552646846729059532921904567518252334823176904765419896169767961417043582577130167884252428573573257876435922638101574560556465818003115552851640096087711255092060234842368 (-1357177004305091460026956503/381325250000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2016145142387810240662446110745480211316365561629614508540046287617888647410629165465787072113041933664184050233798134473327337212553339962941566489877094559974925130517047847846183815667361602542354726204849639802766351042322114574823956115489024 (-443015814929089024923/125000000000000000000:ℚ) true))

private theorem localReplay449_packedTree0OK : localReplay449_packedTree0.check localReplay449_model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 1 true true)=true := by
  decide +kernel

private theorem localReplay449_tree_checked : localReplay449_tree.check localReplay449_model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 1 true true)=true := by
  rw [show localReplay449_tree=localReplay449_packedTree0 from rfl]
  exact localReplay449_packedTree0OK

private theorem localReplay449_scoped_sound_of_rows {n ns nc : ℕ} {M : ClippedChartReplay n ns nc 0}
    {p : ℝ} {a : ℚ} {X : Matrix3} (base : ClippedRowsHold M p a X) {R : RatioRanges}
    (hR : R.Contains X M.core.orders M.core.signs) (localReplay449_tree : ScopedClippedTree ns nc)
    (banks : localReplay449_tree.BanksSound M p X R) (checking : localReplay449_tree.check M R=true) : False := by
  induction localReplay449_tree generalizing R with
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

private theorem localReplay449_numeric300Collision46ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTfalehGrouped4Support16 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay449_model.core.parameters p X localReplay449_model.core.orders localReplay449_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay449_model.core.signs i (localReplay449_model.core.orders i 0))
    (bank : localReplay449_tree.BanksSound localReplay449_model p X ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 1 true true))
    (ranges : ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 1 true true).Contains X localReplay449_model.core.orders localReplay449_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(3 : ℝ) by norm_num).trans_le hL
  have hCore : ClippedRowsHold localReplay449_model p (3:ℚ) X := by
    refine ⟨chart,by norm_num,(by simpa using hL),localReplay449_cap_checked,mainPos,fun j => Fin.elim0 j,?_,?_⟩
    · simp only [localReplay449_model,asRow,Row.eval]
      simp
    · intro j
      apply lpSupportRow_of_norm_support
      intro x
      have h := localReplay449_support_checked j
      have power (i : Fin 3) :
          (localReplay449_directCoeff j i).natAbs^31 * (100000000:ℕ)^21 ≤
            (localReplay449_directUpper j i)^21 * (100000000:ℕ)^31 := by
        have H := Nat.mul_le_mul_right ((100000000:ℕ)^21) (h.1 i).2
        convert H using 1
        rw [show (31:ℕ)=10+21 from rfl,pow_add]
        ac_rfl
      have bound := integer_support_interval (b := (31/10:ℝ)) (m := 31) (n := 21) (D := 100000000)
        (by norm_num) (by norm_num) pPositive (by norm_num) hU (by norm_num)
        (localReplay449_directCoeff j) (localReplay449_directUpper j) (fun i => (h.1 i).1) power h.2 x
      change (∑ i : Fin 3, (((localReplay449_directCoeff j i : ℚ)/100000000 : ℚ) : ℝ)*x i) ≤ lpNorm p x
      norm_num only [Nat.cast_ofNat] at bound
      simpa only [Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat] using bound
  exact localReplay449_scoped_sound_of_rows hCore ranges localReplay449_tree bank localReplay449_tree_checked

theorem exclude300Collision46ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTfalehGrouped4Support16 {p : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
    (ordered : OrderedChart p (localReplay449_model.core.parameters.k:ℝ) (localReplay449_model.core.parameters.A:ℝ)
      (localReplay449_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay449_model.core.orders localReplay449_model.core.signs)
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
    (region : ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 1 true true).Contains (pairOrbitRow P) localReplay449_model.core.orders localReplay449_model.core.signs) : False := by
  have hA : (localReplay449_model.core.parameters.A:ℝ)<3 := by
    change (((2525301/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<localReplay449_model.core.parameters.k := by
    change (1:ℝ)<(((27331/25000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<localReplay449_model.core.parameters.d := by
    change (0:ℝ)<(((693361/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay449_model.core.parameters.firstTail:ℝ)=(251984209979/200000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)=(251984209979/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay449_model.core.parameters.firstTail:ℝ)+(localReplay449_model.core.parameters.secondTail:ℝ)=(576899828123/400000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)+(((14586281633/80000000000:ℚ):ℚ):ℝ)=(576899828123/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (3 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(251984209979/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(3:ℚ)) ⟨251984209979, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(576899828123/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(3:ℚ)) ⟨576899828123, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay449_model.core.signs i (localReplay449_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply localReplay449_numeric300Collision46ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTfalehGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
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
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay450_supportWords : Array ℕ := #[502696230167389768754376922977878809821293205827981784803438790964135253674693305500841570586199681524118678619239135652948805647290736799674750419428780929164454047196976422998951763157490345715134224379319329907715970864156098880339434834668063287231084095201359757713810933140185774033081879211440069900070262011323334243665925767752177399496777429822234852241059657400185509492467839806473717827609250621156183,
  573917907778962298123710318683321772778519533098133200700646012376072483005449224242261871784277270782569367815571594159073992695587422677964374198457562295731650376608173110367176720274916254628805173640201969421716277282325467468238161811927776343782962544891453082275554720065706559241479438246287824372138456235680468595075456416309655368571670680467869640993216319309615008272538265634567984662470104423055870,
  480321870993199056195676144676980365868774531711230494058855799206264606931279786457599733896517743129447575958329304897217787321607622727528200993742381794813993856351017682511662186527346578219010888923911559551941436597880205527186281523592377953605125498448525827623793472286669664831929446850578058997891778851627633642300031443981158898823235889862970901298282612380649013636592255475248149021494174634499118,
  560094708616899337254195720338849716191236628400259047498217705076639604316921994134733660428078572659049662841186229514410476751791219342265735094621538373935676716876246839349660180548783119875443582334159567354338373904763399567808943420422653015047429839055499060987611046922235007988677714949678563916382524015822081879929823259169694255403636774431689639210427337755355846098846365347300168957103086449233195,
  908071768162810186830940957986914320138121632360255083253490684428150108375024136295180786152846954242598114478533758283543381998939200059138300057457535798109376122943468296794511299271965688705803165774055022559400654270785870510056011418891899527706970094110093040494321427131709700361825431920696541345794777236165998632725331596996090802363959335351860599935439498570967503833221153136446791983743019389584319,
  389259079709181365993244710858278383134806952277187362432707176255563525743970222630763863025298778887359326388513734232320299723048135263252220793811337767017106590880527504601562125446235653669379564391136922161084789250229835416640797101514068861243835138426365275936104173873168859899254931882840959410321204927689153188186045253567349288541496609574401280310754263807551273786159866643140844821635429247269837,
  5846207228822201484926590762087814237256143195111362573933479517834259457083586468978853063785639250676320249723866372503272032160413470891133150278643370521047206779016002829246015882271831279469898819715599821545533716586524239293407177258574697969577754318875295941849053381651623062292792205521446066576850981192570207395471952020698073523294675265448935619364465742893643186104038123]

private def localReplay450_model : ClippedChartReplay 64 111 19 0 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![0,1,2],![1,0,2]],![![true,true,true],![true,true,false],![true,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (31/21:ℚ) localReplay450_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(7/8:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3764912803551/5000000000000:ℚ),(154792833587/312500000000:ℚ),(40038613721/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(5/8:ℚ)⟩,⟨(10772173450161/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(5/8:ℚ)⟩,⟨(8027777302747/10000000000000:ℚ),(792989072797/2500000000000:ℚ),(57920900091/250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(7/8:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(309979415097/400000000000:ℚ),(587791367159/1250000000000:ℚ),(288928942579/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(5/8:ℚ)⟩,⟨(816626028767/1250000000000:ℚ),(645622715167/1250000000000:ℚ),(57920900091/250000000000:ℚ)⟩⟩,⟨⟨(7/8:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3358863043827/5000000000000:ℚ),(183796387853/312500000000:ℚ),(288928942579/5000000000000:ℚ)⟩⟩,⟨⟨(7/8:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(139431559871/200000000000:ℚ),(28138162527/50000000000:ℚ),(128598727171/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(5/8:ℚ)⟩,⟨(8191850494029/10000000000000:ℚ),(437512834219/1250000000000:ℚ),(103783952407/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(5/8:ℚ)⟩,⟨(217579036331/312500000000:ℚ),(1237555313777/2500000000000:ℚ),(117957191949/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(13/16:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3857906444151/5000000000000:ℚ),(147043363537/312500000000:ℚ),(40038613721/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(5/8:ℚ),(3/4:ℚ)⟩,⟨(6941018691669/10000000000000:ℚ),(139589012333/312500000000:ℚ),(336891050173/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(5/8:ℚ),(3/4:ℚ)⟩,⟨(7192673491109/10000000000000:ℚ),(145880382319/312500000000:ℚ),(261394610341/1250000000000:ℚ)⟩⟩,⟨⟨(13/16:ℚ),(7/8:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3656420222851/5000000000000:ℚ),(162542303637/312500000000:ℚ),(15240704169/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5781194206019/10000000000000:ℚ),(145880382319/312500000000:ℚ),(15520036183/39062500000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3521312425471/5000000000000:ℚ),(145880382319/312500000000:ℚ),(572805434071/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(25189642481/40000000000:ℚ),(645622715167/1250000000000:ℚ),(697007805853/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5781194206019/10000000000000:ℚ),(145880382319/312500000000:ℚ),(15520036183/39062500000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6125338482173/10000000000000:ℚ),(645622715167/1250000000000:ℚ),(1566087749783/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩],![⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5363769531251/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(5363769531251/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩],![⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩],![⟨(5363769531251/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(5363769531251/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def localReplay450_tree : ScopedClippedTree 111 19 :=
  .split 1 true
  (.split 2 true
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2202087908188009366800663966667225441515272457253725068586804820713845875468710988676214905188650626136817702222691848215680572265250547166799199683043231190703972592494280538925859123658569803123263703375222881257602117627311895013508757639266560 (-1688798771374626172702533/476656562500000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2440003105950996101800949312422322094206427071534546366380746469997873025471463009588184541744211504241494259859365544379566477186566830417354523376500923621183378098736471694812437051678669824224698957352461565584632253685353805037805237790363904 (-1778741950069979865897/500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1343536145045031760978586900222817888475980093794485566606052277586987198834138820009192456183918249423486251954954483449516289271203690103840885706064868526453171932223212800535420597033993208858080610807769653765451341775123017079777251712786688 (-1769549346754116741921/500000000000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2723572922236273418160992639231065281352958695907720586956172897214843809364290407508329164735659333497771278441024782047123218671986489277671733579904604528821406904455943790807343596902332164951144547897810294695642078559974030224040998470549760 (-1348180703380408799686508703/381325250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1636802113864451900218970274387766146843932336977179277274339536314334771217974491829479981757459513403428602544909394119130176284152435878539921605254489791680775070663238450090279383949611598804306924516095488985545935607751363907678769918660864 (-678305906477645524679836527/190662625000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1613956272211631249422111059974155247144512489998803636681682237344981395453392019174050175423845844310582071257825226252386054458621763819274116202525428667202561807173610466193358999892824445193523971652140145069367841208134011789208910843961600 (-673807953724405416159243783/190662625000000000000000000:ℚ) true)))))
  (.split 1 false
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2164947224078456740908515131823558671839676494290769284234935897153775941700396981071837995077535743815982869147078116310501437425028160480494582911117127140176262176408922852861486507178523907298829066534857068597617926090008779276781208382341376 (-84828772133386986225008301/23832828125000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2226520007961777608824833190127093659524461949839144881969953992945889632790313395115688615995542174855176668044999986776502360018308201239480448640348491631241589689633210872040578787330727207337623583654672449632194367474361558818672414754210048 (-271219851734713055215700583/76265050000000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2069091130504729627662591614603738581649951991959553102824504159963103560556926541447777812342180939026816105714902291861336602989993027949021581164908757549899150594030391317047539727831714095639235735181394901187136451640807615071953805748056320 (-142733114115876423729113433/40139500000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1859564717673483932670038327447961866513317694021601794495424792925894223360235840801001606437548830674192215127371657832561840807663181580448163872591202838152951620674542505432904753672160277650132075055590022659762253806210491290958023467774208 (-2711816629154766947478538671/762650500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2027007416039765909112270922481771163306931105855893387484051796924466932776649102487633597995777430940733725231804665830824775811501208916417311896091481084430277629127104785352541652223645111248234833992396917436220438954273815305892986317611264 (-1352475942931892214995884461/381325250000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2162437263630036887946348519176145355248702705695242294691149075429488075489439434316496481715428206631803092243805563587132887542233048257662475787072989661787060996779605202214171257320774645270172203758195472068510277221521381564493193598742658 (-671729279589749124555530421/190662625000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2581298305736788760518364223630950548768738524784425661350710173228104092680552789884453516701667672564978716559797778940285983371412109897727767101989186442722130617009673827281062696452032488385088755847233661922758863242647579598858479458976000 (-2703799320404784462490406229/762650500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2064963369101463534943763065923128687984874380049713959304988784473322642018882941539208000119854978182453210685449641556438948821033009404839296189497961486361872189784610369855024013142563750208287156735386275174306854230322587716614307833532672 (-337467700406737534314831963/95331312500000000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3013723313405793470562266128553489764007600855123736181317630032283786533222709102770890028799778227632650580842326466836856920596107002584867148388551219610793138992362697084079105717306939515575407303033031920172120133430428078551805517898780802 (-2647242017606114194454224347/762650500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2690013899566706895240039790464629256103708538708853572809837943640967011281873406663528549011791846324602019493767405759439420107930736436772606582013251087972974154994988306942704418346807118248827151577312635342595221215298130181917288353427586 (-1765764942212252610219/500000000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2050875052763631541157129433315945856576980979341563895460499331569827969631392052486548890564653542614543711483289685065739720446688695624741198060328250844657381532899067313223743457747392398534758382282388405605685630864198849009586547041456384 (-1771806512187942088623/500000000000000000000:ℚ) true)))))
  (.split 1 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2022163989149945449476036620017025823998373157444477155493319709687261377951148239894901203631206767910111674321749316158532584113757731938367275570276316517514954167843238693607076163006381800092497551636552846746298253058751101100699112028889344 (-1356872419974106946582768097/381325250000000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2202143544433433950029689240012192885358207090574222987346324156051663320179820979049202622953554209185623084965106930165149281683334875551782552004440043692393320709131607968086836589545399197371660693816889639736547847329474105613691975972040960 (-71069576106783344997/20000000000000000000:ℚ) true))))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 810245046786314556601071496779556686558459450354982842253154240675410576337650368937188196915282224120197110265057547646546786891706422999481008492723264737433498630149697556957633941214194139682932268477345302312320782569538568566702830372339968 (-678643071431810038207079169/190662625000000000000000000:ℚ) true)))

private theorem localReplay450_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay450_model.capPower j) (localReplay450_model.caps j) (3:ℚ) := by
  decide +kernel

private def localReplay450_directCaps : Array ℕ := #[9383073459312483384170, 12306807025037963842532, 183196103637027530033755, 157323494022697039027537, 41202136131797912569741, 19743515187671001855444, 17539292320400413769137, 164491608657429002619728, 20869162513671837982654, 56518301828713822925852, 279408248670933897214512, 24456779818416700309724, 43925682586006313022631, 188853686006670344568441, 25604066881587727015002, 145398409161116262822085, 53327231275000830401228, 411174044335268052593315, 12367268762266159190367, 65707932896501195210394, 29731418989724021212910, 168419414029454587414814, 140944727231298031192102, 39150097805509701973893, 175687593159382149618305, 25301245418689176166625, 81208693982628886525035, 30490077289254633285194, 73335301294021127063607, 314144871939354597427799, 142598342382121005044568, 32479117739832901536198, 71246153478149223531882, 310752058123983634763740, 32680194685749912944498, 184893826190218478973844, 143775636737771032409998, 36909363361927394471422, 298208812755339051166204, 154178825529333666625712, 166338400331585311448397, 297025140709866221808248, 36250234541941795811052, 32008870213576279270556, 83684122877190598399136, 30176410419971468419538, 208858216790472862327395, 190383820766704135064243, 35756892326457191710339, 287221218709344068106903, 95504324503977102369566, 91031421411357392057863, 101084590740719625867137, 334024905170075282433643, 444124106190633280532555, 41036857666382663319291, 55113236766980453862949, 94012948848783365160593, 50247260488048227795411, 41502278448249068565396, 423071543677938322163356, 305402043184270335793758, 131929726642568123820217, 50122491875219616786166, 180498694639946897981123, 170046763478313105175247, 3873329696567149905, 83526266591480756020910, 109217087745895797514113, 273051453044730947347896, 43948218424311093427851, 117887255540138963893343, 282646353903860847581148, 202493010513215283552783, 3008297784685358826439, 145832559374760061579260, 284953727933995745982007, 91098845505809162953, 5895446207529000146909, 605964468625228494467576, 297474108553037179548912, 5873900989798548785283, 234569451245964819755310, 385039870177137865166479, 185513341522785544427741, 18038123746773250303458, 68824047405037294905011, 568720746875876208617683, 123673567684572491632727, 67710864036440590832379, 214085116466702741810594, 226282536689825556877679, 12214988950904315635263, 105005935930518076905, 185692388417081766083234, 409224848521058760378631, 130656311477928940988811, 376082877108651330082860, 1850927731119422682476, 207974452404009365472603, 520318400325095463047783, 184744756010811452874629, 93705337833321104054760, 97952627974275277127177, 3009845811713591932741, 1460627599969468058, 215834224361842828329898, 213531479158211637247624, 503900690042408004642185, 12230749774927289296027, 251891105164198846673573]

private def localReplay450_directCoeff (j : Fin 111) (i : Fin 3) : ℤ :=
  let code := localReplay450_supportWords[j.val/16]! >>> (86*(j.val%16))
  (((code >>> (2+28*i.val)) % (2^28)):ℤ)-100000000

private def localReplay450_directUpper (j : Fin 111) (i : Fin 3) : ℕ :=
  (localReplay450_directCaps[j.val]! >>> (27*i.val)) % (2^27)

private abbrev localReplay450_directValid (j : Fin 111) : Prop :=
  (∀ i : Fin 3, (localReplay450_directCoeff j i).natAbs≤100000000 ∧
    (localReplay450_directCoeff j i).natAbs^31≤(100000000:ℕ)^10*(localReplay450_directUpper j i)^21) ∧
  localReplay450_directUpper j 0 + localReplay450_directUpper j 1 + localReplay450_directUpper j 2≤100000000

private def localReplay450_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤111) (j : Fin n) :
    Fin 111 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay450_supportThrough32 : ∀ j : Fin 32,localReplay450_directValid (localReplay450_supportIndex 0 (by decide) j) := by
  decide +kernel

private theorem localReplay450_supportThrough64 : ∀ j : Fin 32,localReplay450_directValid (localReplay450_supportIndex 32 (by decide) j) := by
  decide +kernel

private theorem localReplay450_supportThrough96 : ∀ j : Fin 32,localReplay450_directValid (localReplay450_supportIndex 64 (by decide) j) := by
  decide +kernel

private theorem localReplay450_supportThrough111 : ∀ j : Fin 15,localReplay450_directValid (localReplay450_supportIndex 96 (by decide) j) := by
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
  by_cases h64 : j.val<64
  · let offset : Fin 32 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay450_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay450_supportThrough64 offset
    rwa [atIndex] at valid
  by_cases h96 : j.val<96
  · let offset : Fin 32 := ⟨j.val-64,by omega⟩
    have atIndex : localReplay450_supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := localReplay450_supportThrough96 offset
    rwa [atIndex] at valid
  by_cases h111 : j.val<111
  · let offset : Fin 15 := ⟨j.val-96,by omega⟩
    have atIndex : localReplay450_supportIndex 96 (by decide) offset=j := by
      apply Fin.ext
      change 96+(j.val-96)=j.val
      omega
    have valid := localReplay450_supportThrough111 offset
    rwa [atIndex] at valid
  omega

private def localReplay450_packedTree0 : ScopedClippedTree 111 19 :=
  .split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2202087908188009366800663966667225441515272457253725068586804820713845875468710988676214905188650626136817702222691848215680572265250547166799199683043231190703972592494280538925859123658569803123263703375222881257602117627311895013508757639266560 (-1688798771374626172702533/476656562500000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2440003105950996101800949312422322094206427071534546366380746469997873025471463009588184541744211504241494259859365544379566477186566830417354523376500923621183378098736471694812437051678669824224698957352461565584632253685353805037805237790363904 (-1778741950069979865897/500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1343536145045031760978586900222817888475980093794485566606052277586987198834138820009192456183918249423486251954954483449516289271203690103840885706064868526453171932223212800535420597033993208858080610807769653765451341775123017079777251712786688 (-1769549346754116741921/500000000000000000000:ℚ) true)))

private theorem localReplay450_packedTree0OK : localReplay450_packedTree0.check localReplay450_model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false true).bisect 1 true false).bisect 2 true false).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def localReplay450_packedTree1 : ScopedClippedTree 111 19 :=
  .split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2723572922236273418160992639231065281352958695907720586956172897214843809364290407508329164735659333497771278441024782047123218671986489277671733579904604528821406904455943790807343596902332164951144547897810294695642078559974030224040998470549760 (-1348180703380408799686508703/381325250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1636802113864451900218970274387766146843932336977179277274339536314334771217974491829479981757459513403428602544909394119130176284152435878539921605254489791680775070663238450090279383949611598804306924516095488985545935607751363907678769918660864 (-678305906477645524679836527/190662625000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1613956272211631249422111059974155247144512489998803636681682237344981395453392019174050175423845844310582071257825226252386054458621763819274116202525428667202561807173610466193358999892824445193523971652140145069367841208134011789208910843961600 (-673807953724405416159243783/190662625000000000000000000:ℚ) true)))

private theorem localReplay450_packedTree1OK : localReplay450_packedTree1.check localReplay450_model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false true).bisect 1 true false).bisect 2 true false).bisect 2 true false).bisect 1 false true)=true := by
  decide +kernel

private def localReplay450_packedTree2 : ScopedClippedTree 111 19 :=
  .split 1 false localReplay450_packedTree0 localReplay450_packedTree1

private theorem localReplay450_packedTree2OK : localReplay450_packedTree2.check localReplay450_model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false true).bisect 1 true false).bisect 2 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay450_packedTree0OK,localReplay450_packedTree1OK⟩

private def localReplay450_packedTree3 : ScopedClippedTree 111 19 :=
  .split 1 false
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2164947224078456740908515131823558671839676494290769284234935897153775941700396981071837995077535743815982869147078116310501437425028160480494582911117127140176262176408922852861486507178523907298829066534857068597617926090008779276781208382341376 (-84828772133386986225008301/23832828125000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2226520007961777608824833190127093659524461949839144881969953992945889632790313395115688615995542174855176668044999986776502360018308201239480448640348491631241589689633210872040578787330727207337623583654672449632194367474361558818672414754210048 (-271219851734713055215700583/76265050000000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2069091130504729627662591614603738581649951991959553102824504159963103560556926541447777812342180939026816105714902291861336602989993027949021581164908757549899150594030391317047539727831714095639235735181394901187136451640807615071953805748056320 (-142733114115876423729113433/40139500000000000000000000:ℚ) true))

private theorem localReplay450_packedTree3OK : localReplay450_packedTree3.check localReplay450_model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false true).bisect 1 true false).bisect 2 true false).bisect 2 true true)=true := by
  decide +kernel

private def localReplay450_packedTree4 : ScopedClippedTree 111 19 :=
  .split 2 true localReplay450_packedTree2 localReplay450_packedTree3

private theorem localReplay450_packedTree4OK : localReplay450_packedTree4.check localReplay450_model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false true).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay450_packedTree2OK,localReplay450_packedTree3OK⟩

private def localReplay450_packedTree5 : ScopedClippedTree 111 19 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1859564717673483932670038327447961866513317694021601794495424792925894223360235840801001606437548830674192215127371657832561840807663181580448163872591202838152951620674542505432904753672160277650132075055590022659762253806210491290958023467774208 (-2711816629154766947478538671/762650500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2027007416039765909112270922481771163306931105855893387484051796924466932776649102487633597995777430940733725231804665830824775811501208916417311896091481084430277629127104785352541652223645111248234833992396917436220438954273815305892986317611264 (-1352475942931892214995884461/381325250000000000000000000:ℚ) true))

private theorem localReplay450_packedTree5OK : localReplay450_packedTree5.check localReplay450_model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false true).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def localReplay450_packedTree6 : ScopedClippedTree 111 19 :=
  .split 2 true localReplay450_packedTree4 localReplay450_packedTree5

private theorem localReplay450_packedTree6OK : localReplay450_packedTree6.check localReplay450_model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay450_packedTree4OK,localReplay450_packedTree5OK⟩

private def localReplay450_packedTree7 : ScopedClippedTree 111 19 :=
  .split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2162437263630036887946348519176145355248702705695242294691149075429488075489439434316496481715428206631803092243805563587132887542233048257662475787072989661787060996779605202214171257320774645270172203758195472068510277221521381564493193598742658 (-671729279589749124555530421/190662625000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2581298305736788760518364223630950548768738524784425661350710173228104092680552789884453516701667672564978716559797778940285983371412109897727767101989186442722130617009673827281062696452032488385088755847233661922758863242647579598858479458976000 (-2703799320404784462490406229/762650500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2064963369101463534943763065923128687984874380049713959304988784473322642018882941539208000119854978182453210685449641556438948821033009404839296189497961486361872189784610369855024013142563750208287156735386275174306854230322587716614307833532672 (-337467700406737534314831963/95331312500000000000000000:ℚ) true)))

private theorem localReplay450_packedTree7OK : localReplay450_packedTree7.check localReplay450_model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 2 true false).bisect 1 true false)=true := by
  decide +kernel

private def localReplay450_packedTree8 : ScopedClippedTree 111 19 :=
  .split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3013723313405793470562266128553489764007600855123736181317630032283786533222709102770890028799778227632650580842326466836856920596107002584867148388551219610793138992362697084079105717306939515575407303033031920172120133430428078551805517898780802 (-2647242017606114194454224347/762650500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2690013899566706895240039790464629256103708538708853572809837943640967011281873406663528549011791846324602019493767405759439420107930736436772606582013251087972974154994988306942704418346807118248827151577312635342595221215298130181917288353427586 (-1765764942212252610219/500000000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2050875052763631541157129433315945856576980979341563895460499331569827969631392052486548890564653542614543711483289685065739720446688695624741198060328250844657381532899067313223743457747392398534758382282388405605685630864198849009586547041456384 (-1771806512187942088623/500000000000000000000:ℚ) true)))

private theorem localReplay450_packedTree8OK : localReplay450_packedTree8.check localReplay450_model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def localReplay450_packedTree9 : ScopedClippedTree 111 19 :=
  .split 1 true localReplay450_packedTree7 localReplay450_packedTree8

private theorem localReplay450_packedTree9OK : localReplay450_packedTree9.check localReplay450_model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay450_packedTree7OK,localReplay450_packedTree8OK⟩

private def localReplay450_packedTree10 : ScopedClippedTree 111 19 :=
  .split 1 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2022163989149945449476036620017025823998373157444477155493319709687261377951148239894901203631206767910111674321749316158532584113757731938367275570276316517514954167843238693607076163006381800092497551636552846746298253058751101100699112028889344 (-1356872419974106946582768097/381325250000000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2202143544433433950029689240012192885358207090574222987346324156051663320179820979049202622953554209185623084965106930165149281683334875551782552004440043692393320709131607968086836589545399197371660693816889639736547847329474105613691975972040960 (-71069576106783344997/20000000000000000000:ℚ) true))

private theorem localReplay450_packedTree10OK : localReplay450_packedTree10.check localReplay450_model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 2 true true)=true := by
  decide +kernel

private def localReplay450_packedTree11 : ScopedClippedTree 111 19 :=
  .split 2 true localReplay450_packedTree9 localReplay450_packedTree10

private theorem localReplay450_packedTree11OK : localReplay450_packedTree11.check localReplay450_model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay450_packedTree9OK,localReplay450_packedTree10OK⟩

private def localReplay450_packedTree12 : ScopedClippedTree 111 19 :=
  .leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 810245046786314556601071496779556686558459450354982842253154240675410576337650368937188196915282224120197110265057547646546786891706422999481008492723264737433498630149697556957633941214194139682932268477345302312320782569538568566702830372339968 (-678643071431810038207079169/190662625000000000000000000:ℚ) true)

private theorem localReplay450_packedTree12OK : localReplay450_packedTree12.check localReplay450_model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 2 true true)=true := by
  decide +kernel

private def localReplay450_packedTree13 : ScopedClippedTree 111 19 :=
  .split 2 true localReplay450_packedTree11 localReplay450_packedTree12

private theorem localReplay450_packedTree13OK : localReplay450_packedTree13.check localReplay450_model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay450_packedTree11OK,localReplay450_packedTree12OK⟩

private def localReplay450_packedTree14 : ScopedClippedTree 111 19 :=
  .split 1 true localReplay450_packedTree6 localReplay450_packedTree13

private theorem localReplay450_packedTree14OK : localReplay450_packedTree14.check localReplay450_model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay450_packedTree6OK,localReplay450_packedTree13OK⟩

private theorem localReplay450_tree_checked : localReplay450_tree.check localReplay450_model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false true)=true := by
  rw [show localReplay450_tree=localReplay450_packedTree14 from rfl]
  exact localReplay450_packedTree14OK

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

private theorem localReplay450_numeric300Collision46ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTfalfGrouped4Support16 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay450_model.core.parameters p X localReplay450_model.core.orders localReplay450_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay450_model.core.signs i (localReplay450_model.core.orders i 0))
    (bank : localReplay450_tree.BanksSound localReplay450_model p X (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false true))
    (ranges : (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false true).Contains X localReplay450_model.core.orders localReplay450_model.core.signs) : False := by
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

theorem exclude300Collision46ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTfalfGrouped4Support16 {p : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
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
    (region : (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false true).Contains (pairOrbitRow P) localReplay450_model.core.orders localReplay450_model.core.signs) : False := by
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
  apply localReplay450_numeric300Collision46ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTfalfGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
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
            · exact fun _ j => Fin.elim0 j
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
        · exact fun _ j => Fin.elim0 j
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
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay451_supportWords : Array ℕ := #[388533262436504801156066220154405180390364467209184292784225360722920497227375169721398901677751857360774976075845529363309225029448413548582620150309055789913886319984026714691532304412481206771244511474306815389758437359920653154595344334191217644991859554681754031672120299195779410445498807147320463414947656191097462712172282003931159081791813670857499325949583116929249295083960146253669923641439816938246835,
  617691230093856328448769923834102041597720254226304249355126261959907671676671714445063952148258511713290835820078090180748422681895523894508427694071720268506582337545510913464785705132638049900835855027501422015315675694179206151610416705048495150645130704608487339585254258879558678205096003249035929445664300188083681747121783264900195653929906531013300733728954435583179586690808160277818954600185687747143589,
  591074944269687727485146623774337959034227179901136214877783125484062096014848232680491199148829523549004839502004990152887516855915684616026503044256937715043867261231701765906011956606018334481257917017358497625968655350637969361401680765309257784712972842873012438976686202318450681634351681457798790629801213354139163547754827509829070352464821777952425707612302041736890391856740795149745672356596412055683209,
  1137721796361402210590251882802827464852334963202874687548074725163141213353519820110458301922672346110985911207879598918518970324078910887452617030194251681770882417416045458112678056448088707900802772916511494179034004855802275624662269987628901215688137401457439282513162811266036846770737830794347805234979985334374432120100948300005861040422218253288206516504743323349504024542224103652793441717634986504583610,
  389662177837862416711968147267703137818366713584309459409688880190187714583321823601640667362607672318968269038063531500335044885518549023638906028296442802998203994931056962454670625199164469721073708226116535830280090078974755688916585701015687185999681323069612074233864883369874080761402878682606611344612570891109726303588686929222151984689869162026748194610159802707208926778476508312376061096926158643880265,
  745443500762473534108282427950913102836832995478242628529176851999302385922901720083412886333501549759646189105021528329309005338724464292832993249569845858062729579925539127500502172792819856639389450542898160124764052055715135789150452471786117470955530541667144107879908349454461015600744610267360545774576808439201663408729550268387352406729955112989404982149420822815642655865132569680238277085304012800510577,
  793693245771421520019549651965281175584783020304317904043420796599722002610339659876640031363850696096579924722044956901007554429071992546139273054632359136126968948553689200219996681440349123478009935543389901673480437420533529609989541747673616456456967239225783011287087314837464396618930662205649154920614893183452662062370132941444609897726654820376815529721099817432514628863506253024240692920592859915935518,
  225111730480673971885995547685737328607730844496916435357846223724815759112498]

private def localReplay451_model : ClippedChartReplay 64 115 22 0 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![0,1,2],![1,0,2]],![![true,true,true],![true,true,false],![true,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (31/21:ℚ) localReplay451_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8711550119403/10000000000000:ℚ),(844434497929/2500000000000:ℚ),(1017316715621/7500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(5/8:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8980833331541/10000000000000:ℚ),(35489644593/125000000000:ℚ),(661938628003/6250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7792179692861/10000000000000:ℚ),(1630149639/3125000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(5/8:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2076906325299/2500000000000:ℚ),(489538051999/1250000000000:ℚ),(348767088721/5000000000000:ℚ)⟩⟩,⟨⟨(5/8:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4239187187457/5000000000000:ℚ),(230539936523/625000000000:ℚ),(40038613721/625000000000:ℚ)⟩⟩,⟨⟨(5/8:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(462791729561/625000000000:ℚ),(230539936523/625000000000:ℚ),(697007805853/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(7/8:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3764912803551/5000000000000:ℚ),(154792833587/312500000000:ℚ),(282364698057/1750000000000:ℚ)⟩⟩,⟨⟨(7/8:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3358863043827/5000000000000:ℚ),(183796387853/312500000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(5/8:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8191850494029/10000000000000:ℚ),(138035538827/312500000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(7/8:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3764912803551/5000000000000:ℚ),(154792833587/312500000000:ℚ),(40038613721/625000000000:ℚ)⟩⟩,⟨⟨(5/8:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7192673491109/10000000000000:ℚ),(1781321035041/3125000000000:ℚ),(661938628003/6250000000000:ℚ)⟩⟩,⟨⟨(5/8:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2076906325299/2500000000000:ℚ),(489538051999/1250000000000:ℚ),(1017316715621/7500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(7/8:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(309979415097/400000000000:ℚ),(587791367159/1250000000000:ℚ),(288928942579/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(7/8:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4905916192297/7500000000000:ℚ),(587791367159/1250000000000:ℚ),(561447273853/1875000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5781194206019/10000000000000:ℚ),(5463659407171/7500000000000:ℚ),(1017316715621/7500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(718178295591/1000000000000:ℚ),(1058091317/1953125000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(7/8:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3358863043827/5000000000000:ℚ),(183796387853/312500000000:ℚ),(288928942579/5000000000000:ℚ)⟩⟩,⟨⟨(7/8:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(5662687698109/10000000000000:ℚ),(28138162527/50000000000:ℚ),(1566087749783/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2050406932893/2500000000000:ℚ),(2198791383689/5000000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(7/8:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(6180101674739/10000000000000:ℚ),(5064751938451/7500000000000:ℚ),(1017316715621/7500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(526921343293/625000000000:ℚ),(2084234503131/5000000000000:ℚ),(128598727171/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2441406250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(2441406250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(2441406250001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(6699218750001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(6699218750001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(2441406250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2441406250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(6699218750001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(6699218750001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(6699218750001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(6699218750001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def localReplay451_tree : ScopedClippedTree 115 22 :=
  .split 2 false
  (.split 1 false
  (.split 0 false
  (.split 1 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2466424045217095981332015223718546344619222084954540559655330409139916966861948438557314513848359295097377986030372755101740288053387659771793813052349577114202133306715277519870120425380992145855325955072939059897660487253337844926648359020527872 (-555437873624459757/156250000000000000:ℚ) true))
  (.split 1 true
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1672346511784477219693950857644091276779853632304584231965874642236877828076297961716982378374237195755699931332114491972799642094971337009114808451677290457032415571861616577557545331855983449675865833842082371377103619623700149040579425812467971 (-444924010313780721319/125000000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2620248912967034487676013882810698280571807435775397693313590914055586572884736889157154446138671750286635283762987540245092779150258307683194223338472859773107757324018603284197119195237042644868813188700789009825303024993218494235998990402392193 (-429717609218879611/125000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2420998587597072868144563085679663585237889914883111486999249674816342685507102306303456606515396025784273328203484887268643275976177526581598689212190372420042910773617383944090907272718469261484955829624338019647486844704184782592793947079766279 (-21171319759945415668629/5958207031250000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2427945877228191791479219827815636440186085158863270935238988618893692435519618043773417633172245464460535669065392862234054434980444169668714124297140461045114333607663533816290280677606970426974279649037918400466212846733294065136642565701021960 (-108565073919788618857961413/30506020000000000000000000:ℚ) true))))
  (.split 1 false
  (.split 0 false
  (.split 1 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1506799456990055121761848421113331351783124859989919709330497493422176839264345825584118628866709805765722372678560574658665970889375219396456905502042102738383524564002472260184307283134740118616069445761250325837188157761327940109683938462490889 (-3382063283522824014160022199/953313125000000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1746062375076425364770847555328753832123858072442448411624842956187417548499887028420922598589025726111682264077885269904568605375413586228221085337907345987446348565287009773295226365043919108567093463294139117631111336695353329618537241627889931 (-8858828729578571982483/2500000000000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2651281852137657965112746311464929517716118583970022615005515306678677115808914981144829852762691342568884056702776277490354164389253345337057119556092276819827831367428513806066377905743430680882655787155372589843888898248902946855003121285873792 (-864867787943702487/250000000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2207449799246917555813840224348318687540638209107087392317422163556751591930665207208990317875527067632176806527549805599160610065333073188752800357042620923721231060196872174565537630002741812928732035083242545356133857581059793464494228457316623 (-444076505372048349/125000000000000000:ℚ) true)))
  (.split 0 false
  (.split 1 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1176242956064862603443488168722544887926385191575628580253539066749132528876785431221623165823975182586542506786451883284825831302923358627432869291029415232942656677004679692290570995815672936785871823808918770547222980203322319593601148810457353 (-1692883068544288700141187501/476656562500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1808669664933302762282494685764158875361767051677140999809551915055154695109337224109399048489560624297850028075609613249358168431796683642195877875435602892430643503577428421073123020852613713310335335247516703741429814653834539777434963340661003 (-1110972804060525623067/312500000000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2497640016174515333036864458661963046758165120773571608630575054532739603331813792621442970260799161365857710538563143397956256020465960187663277076266703201368242807609502512029533644773122680752694973411030109977592185188344480123315834578931840 (-436810055569509563/125000000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1819457782971623793138302916384102319665413759442472147218865548779628501599959725576679696989501827763796057710247417268296996764845864018871713322183133087026876026462655545796684323853138666155637285655769317287260322415104270085067996851388544 (-222464305875094389/62500000000000000:ℚ) true)))))
  (.split 1 false
  (.split 0 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1532836646816156854388597247688547024959967842235379505534640764325097019934547712987646766575660867748331645967581065835731733129180304135122370568225379328307018047014516864973593093215604318513348561668619301561827433032458471347235452338577536 (-885362246649900362351/250000000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1541176613774217910112537747672789106663617434992757494053811720643657412100088139975114157850018879536076412854921238815801175658329277769393060715382754824195016374808499496483117273303248058804357453828372631314447883395050019282199082170712193 (-221432624891133169987/62500000000000000000:ℚ) true)))
  (.split 1 false
  (.split 0 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1174004482782199157975429101868971491011439706464166717620898065726111472269633718423129074573143490762231270349233508345476622263421785882108045632226933800740672567172349084216546703759141846044525415438517548072033043885779678419237880192573568 (-6205048975281721829751/1750000000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1228561082900904707770894379108752645474021858332044645842790110417545650390231569056534741249546677407612654234647039437197322230198027383541558914085610581833406666696511479831307255635897177152137732923764439810363246820943669815413189931802895 (-6202828444757419816937/1750000000000000000000:ℚ) true)))
  (.split 0 false
  (.split 1 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 816360267194549710493210805566128909046900964667930391242885512468371777256562732720903356345777153868884103613345137897274238335074781030584652464979689146103179281487751497432708743586712043383289902183781477112292556443404560046375628075356288 (-336121988706413556177478101/95331312500000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1158470040814236716079055248086151468043864676654745397290217509567127670295783353896776454667787451165585243022051304662828887163603124977144658462186439298714050344980721027692906312676018905279374165897013705105969141695562430532639979464806659 (-35547118378044039/10000000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1129278385269686930282284538602566451187222031796902879488393528611158647509206030155138000001697097676138759355013359805708304968214183367734988838375798368729315330134817090207506084737423553143996065989939135966645600870703363929195849359876227 (-3555181415641441429/1000000000000000000:ℚ) true)))))

private theorem localReplay451_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay451_model.capPower j) (localReplay451_model.caps j) (3:ℚ) := by
  decide +kernel

private def localReplay451_directCaps : Array ℕ := #[633397385102159539, 201200378727064566863224, 369065193944055726309, 94026706039155568100207, 49738537448169590042, 194988239529618584350877, 189332208798078705417, 210275023803050748265265, 147058716980060439213108, 200922524668127639445693, 148151164057780336583272, 163935863321815669120, 139190388131595349659118, 3801525557696111541375, 170046763478313105175247, 411174044335268052593315, 489211895949747175107925, 3873329696567149905, 568720746875876208617683, 701359518748239953408, 210554066766528170126204, 627446433618556385324, 325713756346322395368395, 22752414741912239477095, 388468439544350448235, 400946314843483316916905, 117826621679431025945473, 4824053133531716520529, 491956602441561475262, 435704177500469696574051, 347053471878286006458, 808667785157745438346, 15977073411672269398112, 771396018383669380004, 181177474089429737774, 110979280528189630710127, 120089225670126827346, 152213014753947550842832, 5873577787213900163535, 161685024181309317816, 11966749963571490362410, 140050413528254448377497, 144191490672701111192680, 157361873738736333101, 670557638136483021853937, 1099566361323481025, 299727410382527778463486, 14383476338173759806817, 22104226717490857598157, 166315738086905964881, 952314465858158128797, 200712530583494293633628, 7721370108785462921947, 136884578444649621468234, 126407950585830415181, 16335439830019057580470, 179210328812568483484777, 131781911730444629019, 162410028863584693946596, 149454163937521727552, 178025321913837279324, 163592530004842809667174, 180498694639946897981123, 1421706726090873283596984, 264794590390543893285922, 20700532499099968429650, 172185539630242971653213, 270306970960116115517, 208375279347316528317936, 4733398554415354907317, 326674230347461791831107, 268661616686304193417746, 1023082240985413733931, 329955750986615407815296, 214069594857645170546540, 1008808180016992037790, 1252991550117068524267, 9383073459312483384170, 16872057699561661128225, 408143606103036186985534, 68708170480245018207444, 171844578187111763767, 624874363605334882319841, 7557875193138466578390, 40183962285343036964616, 5373376084545126425322, 380755089786349578560899, 126097583052413596958861, 137389019125221369543697, 92225463157382721305735, 424100203314512853383935, 485303940831471902381962, 36425467060349153131, 180227762558143544055709, 174840106158124417270058, 184156234282239605055384, 94012948848783365160593, 6650291829337545522702, 366145685369718588089575, 244184857494044515437426, 9316693103660690637401, 19488449277013029222457, 17848979359742363355875, 21366453431135848881756, 396300690074305897480643, 181464574641600608250789, 438950822979042495318240, 4858393703464394372547, 43026730837182404824611, 28125508590018376705253, 427133683886287421876863, 292506624043543375772377, 2205683209035251643812, 13760503950848608868453, 311633592010278991196184]

private def localReplay451_directCoeff (j : Fin 115) (i : Fin 3) : ℤ :=
  let code := localReplay451_supportWords[j.val/16]! >>> (86*(j.val%16))
  (((code >>> (2+28*i.val)) % (2^28)):ℤ)-100000000

private def localReplay451_directUpper (j : Fin 115) (i : Fin 3) : ℕ :=
  (localReplay451_directCaps[j.val]! >>> (27*i.val)) % (2^27)

private abbrev localReplay451_directValid (j : Fin 115) : Prop :=
  (∀ i : Fin 3, (localReplay451_directCoeff j i).natAbs≤100000000 ∧
    (localReplay451_directCoeff j i).natAbs^31≤(100000000:ℕ)^10*(localReplay451_directUpper j i)^21) ∧
  localReplay451_directUpper j 0 + localReplay451_directUpper j 1 + localReplay451_directUpper j 2≤100000000

private def localReplay451_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤115) (j : Fin n) :
    Fin 115 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay451_supportThrough32 : ∀ j : Fin 32,localReplay451_directValid (localReplay451_supportIndex 0 (by decide) j) := by
  decide +kernel

private theorem localReplay451_supportThrough64 : ∀ j : Fin 32,localReplay451_directValid (localReplay451_supportIndex 32 (by decide) j) := by
  decide +kernel

private theorem localReplay451_supportThrough96 : ∀ j : Fin 32,localReplay451_directValid (localReplay451_supportIndex 64 (by decide) j) := by
  decide +kernel

private theorem localReplay451_supportThrough115 : ∀ j : Fin 19,localReplay451_directValid (localReplay451_supportIndex 96 (by decide) j) := by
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
  by_cases h115 : j.val<115
  · let offset : Fin 19 := ⟨j.val-96,by omega⟩
    have atIndex : localReplay451_supportIndex 96 (by decide) offset=j := by
      apply Fin.ext
      change 96+(j.val-96)=j.val
      omega
    have valid := localReplay451_supportThrough115 offset
    rwa [atIndex] at valid
  omega

private def localReplay451_packedTree0 : ScopedClippedTree 115 22 :=
  .split 1 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2466424045217095981332015223718546344619222084954540559655330409139916966861948438557314513848359295097377986030372755101740288053387659771793813052349577114202133306715277519870120425380992145855325955072939059897660487253337844926648359020527872 (-555437873624459757/156250000000000000:ℚ) true))
  (.split 1 true
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1672346511784477219693950857644091276779853632304584231965874642236877828076297961716982378374237195755699931332114491972799642094971337009114808451677290457032415571861616577557545331855983449675865833842082371377103619623700149040579425812467971 (-444924010313780721319/125000000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2620248912967034487676013882810698280571807435775397693313590914055586572884736889157154446138671750286635283762987540245092779150258307683194223338472859773107757324018603284197119195237042644868813188700789009825303024993218494235998990402392193 (-429717609218879611/125000000000000000:ℚ) true)))

private theorem localReplay451_packedTree0OK : localReplay451_packedTree0.check localReplay451_model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def localReplay451_packedTree1 : ScopedClippedTree 115 22 :=
  .split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2420998587597072868144563085679663585237889914883111486999249674816342685507102306303456606515396025784273328203484887268643275976177526581598689212190372420042910773617383944090907272718469261484955829624338019647486844704184782592793947079766279 (-21171319759945415668629/5958207031250000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2427945877228191791479219827815636440186085158863270935238988618893692435519618043773417633172245464460535669065392862234054434980444169668714124297140461045114333607663533816290280677606970426974279649037918400466212846733294065136642565701021960 (-108565073919788618857961413/30506020000000000000000000:ℚ) true))

private theorem localReplay451_packedTree1OK : localReplay451_packedTree1.check localReplay451_model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true)=true := by
  decide +kernel

private def localReplay451_packedTree2 : ScopedClippedTree 115 22 :=
  .split 0 false localReplay451_packedTree0 localReplay451_packedTree1

private theorem localReplay451_packedTree2OK : localReplay451_packedTree2.check localReplay451_model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay451_packedTree0OK,localReplay451_packedTree1OK⟩

private def localReplay451_packedTree3 : ScopedClippedTree 115 22 :=
  .split 0 false
  (.split 1 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1506799456990055121761848421113331351783124859989919709330497493422176839264345825584118628866709805765722372678560574658665970889375219396456905502042102738383524564002472260184307283134740118616069445761250325837188157761327940109683938462490889 (-3382063283522824014160022199/953313125000000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1746062375076425364770847555328753832123858072442448411624842956187417548499887028420922598589025726111682264077885269904568605375413586228221085337907345987446348565287009773295226365043919108567093463294139117631111336695353329618537241627889931 (-8858828729578571982483/2500000000000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2651281852137657965112746311464929517716118583970022615005515306678677115808914981144829852762691342568884056702776277490354164389253345337057119556092276819827831367428513806066377905743430680882655787155372589843888898248902946855003121285873792 (-864867787943702487/250000000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2207449799246917555813840224348318687540638209107087392317422163556751591930665207208990317875527067632176806527549805599160610065333073188752800357042620923721231060196872174565537630002741812928732035083242545356133857581059793464494228457316623 (-444076505372048349/125000000000000000:ℚ) true))

private theorem localReplay451_packedTree3OK : localReplay451_packedTree3.check localReplay451_model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 1 false false)=true := by
  decide +kernel

private def localReplay451_packedTree4 : ScopedClippedTree 115 22 :=
  .split 0 false
  (.split 1 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1176242956064862603443488168722544887926385191575628580253539066749132528876785431221623165823975182586542506786451883284825831302923358627432869291029415232942656677004679692290570995815672936785871823808918770547222980203322319593601148810457353 (-1692883068544288700141187501/476656562500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1808669664933302762282494685764158875361767051677140999809551915055154695109337224109399048489560624297850028075609613249358168431796683642195877875435602892430643503577428421073123020852613713310335335247516703741429814653834539777434963340661003 (-1110972804060525623067/312500000000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2497640016174515333036864458661963046758165120773571608630575054532739603331813792621442970260799161365857710538563143397956256020465960187663277076266703201368242807609502512029533644773122680752694973411030109977592185188344480123315834578931840 (-436810055569509563/125000000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1819457782971623793138302916384102319665413759442472147218865548779628501599959725576679696989501827763796057710247417268296996764845864018871713322183133087026876026462655545796684323853138666155637285655769317287260322415104270085067996851388544 (-222464305875094389/62500000000000000:ℚ) true))

private theorem localReplay451_packedTree4OK : localReplay451_packedTree4.check localReplay451_model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 1 false true)=true := by
  decide +kernel

private def localReplay451_packedTree5 : ScopedClippedTree 115 22 :=
  .split 1 false localReplay451_packedTree3 localReplay451_packedTree4

private theorem localReplay451_packedTree5OK : localReplay451_packedTree5.check localReplay451_model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay451_packedTree3OK,localReplay451_packedTree4OK⟩

private def localReplay451_packedTree6 : ScopedClippedTree 115 22 :=
  .split 1 false localReplay451_packedTree2 localReplay451_packedTree5

private theorem localReplay451_packedTree6OK : localReplay451_packedTree6.check localReplay451_model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay451_packedTree2OK,localReplay451_packedTree5OK⟩

private def localReplay451_packedTree7 : ScopedClippedTree 115 22 :=
  .split 0 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1532836646816156854388597247688547024959967842235379505534640764325097019934547712987646766575660867748331645967581065835731733129180304135122370568225379328307018047014516864973593093215604318513348561668619301561827433032458471347235452338577536 (-885362246649900362351/250000000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1541176613774217910112537747672789106663617434992757494053811720643657412100088139975114157850018879536076412854921238815801175658329277769393060715382754824195016374808499496483117273303248058804357453828372631314447883395050019282199082170712193 (-221432624891133169987/62500000000000000000:ℚ) true))

private theorem localReplay451_packedTree7OK : localReplay451_packedTree7.check localReplay451_model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false true).bisect 1 false false)=true := by
  decide +kernel

private def localReplay451_packedTree8 : ScopedClippedTree 115 22 :=
  .split 0 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1174004482782199157975429101868971491011439706464166717620898065726111472269633718423129074573143490762231270349233508345476622263421785882108045632226933800740672567172349084216546703759141846044525415438517548072033043885779678419237880192573568 (-6205048975281721829751/1750000000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1228561082900904707770894379108752645474021858332044645842790110417545650390231569056534741249546677407612654234647039437197322230198027383541558914085610581833406666696511479831307255635897177152137732923764439810363246820943669815413189931802895 (-6202828444757419816937/1750000000000000000000:ℚ) true))

private theorem localReplay451_packedTree8OK : localReplay451_packedTree8.check localReplay451_model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false true).bisect 1 false true).bisect 1 false false)=true := by
  decide +kernel

private def localReplay451_packedTree9 : ScopedClippedTree 115 22 :=
  .split 0 false
  (.split 1 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 816360267194549710493210805566128909046900964667930391242885512468371777256562732720903356345777153868884103613345137897274238335074781030584652464979689146103179281487751497432708743586712043383289902183781477112292556443404560046375628075356288 (-336121988706413556177478101/95331312500000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1158470040814236716079055248086151468043864676654745397290217509567127670295783353896776454667787451165585243022051304662828887163603124977144658462186439298714050344980721027692906312676018905279374165897013705105969141695562430532639979464806659 (-35547118378044039/10000000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1129278385269686930282284538602566451187222031796902879488393528611158647509206030155138000001697097676138759355013359805708304968214183367734988838375798368729315330134817090207506084737423553143996065989939135966645600870703363929195849359876227 (-3555181415641441429/1000000000000000000:ℚ) true))

private theorem localReplay451_packedTree9OK : localReplay451_packedTree9.check localReplay451_model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false true).bisect 1 false true).bisect 1 false true)=true := by
  decide +kernel

private def localReplay451_packedTree10 : ScopedClippedTree 115 22 :=
  .split 1 false localReplay451_packedTree8 localReplay451_packedTree9

private theorem localReplay451_packedTree10OK : localReplay451_packedTree10.check localReplay451_model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay451_packedTree8OK,localReplay451_packedTree9OK⟩

private def localReplay451_packedTree11 : ScopedClippedTree 115 22 :=
  .split 1 false localReplay451_packedTree7 localReplay451_packedTree10

private theorem localReplay451_packedTree11OK : localReplay451_packedTree11.check localReplay451_model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay451_packedTree7OK,localReplay451_packedTree10OK⟩

private def localReplay451_packedTree12 : ScopedClippedTree 115 22 :=
  .split 2 false localReplay451_packedTree6 localReplay451_packedTree11

private theorem localReplay451_packedTree12OK : localReplay451_packedTree12.check localReplay451_model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay451_packedTree6OK,localReplay451_packedTree11OK⟩

private theorem localReplay451_tree_checked : localReplay451_tree.check localReplay451_model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true false)=true := by
  rw [show localReplay451_tree=localReplay451_packedTree12 from rfl]
  exact localReplay451_packedTree12OK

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

private theorem localReplay451_numeric300Collision46ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTfbkGrouped4Support16 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay451_model.core.parameters p X localReplay451_model.core.orders localReplay451_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay451_model.core.signs i (localReplay451_model.core.orders i 0))
    (bank : localReplay451_tree.BanksSound localReplay451_model p X ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true false))
    (ranges : ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true false).Contains X localReplay451_model.core.orders localReplay451_model.core.signs) : False := by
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

theorem exclude300Collision46ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTfbkGrouped4Support16 {p : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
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
    (region : ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true false).Contains (pairOrbitRow P) localReplay451_model.core.orders localReplay451_model.core.signs) : False := by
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
  apply localReplay451_numeric300Collision46ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTfbkGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
  · constructor
    · constructor
      · constructor
        · exact fun _ j => Fin.elim0 j
        · constructor
          · exact fun _ j => Fin.elim0 j
          · exact fun _ j => Fin.elim0 j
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
            · exact fun _ j => Fin.elim0 j
          · exact fun _ j => Fin.elim0 j
        · exact fun _ j => Fin.elim0 j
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
          · exact fun _ j => Fin.elim0 j
        · exact fun _ j => Fin.elim0 j
  · constructor
    · constructor
      · exact fun _ j => Fin.elim0 j
      · exact fun _ j => Fin.elim0 j
    · constructor
      · constructor
        · exact fun _ j => Fin.elim0 j
        · exact fun _ j => Fin.elim0 j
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
          · exact fun _ j => Fin.elim0 j
        · exact fun _ j => Fin.elim0 j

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

private def localReplay452_supportWords : Array ℕ := #[333032787780371759251410599664841763926467118701453643631218034636468573886252190048499669838194550107332093407119893407167640085540907094396726574720102786188937324384011344600664092075106911208538882892466127152050667157251343037689232180655249977805933249316977548167877808196958607945929699842911222143275107153745867066745219055556340689476349576932770602618113213501211034116505811361009562894544386666316572,
  738553828314135567990626140204011435125655440162839044215471261966054852349470216366626414392210586501050023760062471520479133855754294630174540981180864470286741559825407573311078053991015830661423172291492515021983559169967727660169745107882732412031107128849458669733167167914925654697562544884259665886583051556746032932338560441937597288250287470433355408415995116692969989861548539863654880172848229589981514,
  86466172757240771428247112169039824952671938105086868668545294938911084907069642909513420402768119562776220732370501054212889199729707176860515019987898523288849426517042597995105883083270534528425450797955407084811398461201310640907434471875817832722426503047661822367145862711878271605529141183192221667505895199118824799097124123118256349858194363145042293925]

private def localReplay452_model : ClippedChartReplay 64 46 12 0 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![0,1,2],![1,0,2]],![![true,true,true],![true,true,false],![true,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (31/21:ℚ) localReplay452_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7792179692861/10000000000000:ℚ),(1630149639/3125000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8711550119403/10000000000000:ℚ),(844434497929/2500000000000:ℚ),(1017316715621/7500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7121851197247/10000000000000:ℚ),(2084234503131/5000000000000:ℚ),(1566087749783/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5781194206019/10000000000000:ℚ),(5463659407171/7500000000000:ℚ),(1017316715621/7500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(718178295591/1000000000000:ℚ),(1058091317/1953125000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(7/8:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(309979415097/400000000000:ℚ),(587791367159/1250000000000:ℚ),(288928942579/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(7/8:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4905916192297/7500000000000:ℚ),(587791367159/1250000000000:ℚ),(561447273853/1875000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(7/8:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3764912803551/5000000000000:ℚ),(154792833587/312500000000:ℚ),(40038613721/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7121851197247/10000000000000:ℚ),(1639283959007/2500000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2050406932893/2500000000000:ℚ),(2198791383689/5000000000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(7/8:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3358863043827/5000000000000:ℚ),(183796387853/312500000000:ℚ),(288928942579/5000000000000:ℚ)⟩⟩,⟨⟨(7/8:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(5662687698109/10000000000000:ℚ),(28138162527/50000000000:ℚ),(1566087749783/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(6699218750001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(6699218750001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(6699218750001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def localReplay452_tree : ScopedClippedTree 46 12 :=
  .split 1 false
  (.split 0 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1249887528905627441574938748134126847885444547183081603603516656001457937780264902425443085519825896164423432781875299498105688505800451527571183875411772846451547799081785644913105184613614087720155115156909607630801696554984565486429992912728320 (-13860902964315963877/3906250000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1467985752431134239031238609038985098963502797112215004682394024103541324458583485328534363823724379015715717807795502791805099431511479952123750718646531754504015625818649964250593339057725019204258951060275693446054926639577900315119412681163011 (-1352898718921334682215546753/381325250000000000000000000:ℚ) true)))
  (.split 1 false
  (.split 0 false
  (.split 1 true
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 820892146738153438786435724561435751239172809161837541524153812780769105011528283914144601523425207108666929499746476208277910007635309593234400143938753536568018784591094781758847567867475175748516432210443639493454927341527553835777044939407616 (-70885213984430161317/20000000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1223494433809170798708381434454188865438599712756757608687040890052531605097685066982659526313634934897056259622585841124634418932239022214595477634937338995442347672588276586934502448393195077591184585210534557415047921174019301856304530731114624 (-110090255469789933/31250000000000000:ℚ) true)))
  (.split 1 true
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 975063673097806863731672331079189020538064363693921925873351142945243277132245981527523330254965317238401912713622249484100608766687771600448923209141587298956714851693409474283230020265004980280190615253673477078701694905331151411729199392698627 (-174730539356606877601/50000000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1400810794546939473244927269205885582264009877405733833091857254455974748654450808919755378162804974931013514278077473023540749411994556627058018858682271822427904212645246627948775890815898146857410489593239954239493370696114346065231364952019203 (-1754127985159194014783/500000000000000000000:ℚ) true))))
  (.split 1 true
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 536716556969806716013144489673543095678863169776131845955182426991695208650611627089889354845345028938331883223427976633429499974843124168675744276841752995881892876788276912071966890204565363162762739129243595605190928094592067298343199018610952 (-1768867622250084881109/500000000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 805748096177689944780397377155984452972991013465181716398513795011039592956183161702977521786346588247193226006004377055240666745313012367000835836176320943760393577308648854857034851402054057617048575551096440992212788715965560287237530164265224 (-35566878031057441623/10000000000000000000:ℚ) true))))

private theorem localReplay452_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay452_model.capPower j) (localReplay452_model.caps j) (3:ℚ) := by
  decide +kernel

private def localReplay452_directCaps : Array ℕ := #[624874363605334882319841, 94012948848783365160593, 2205683209035251643812, 705151838046358612968486, 33851022707569938133125, 17073264914499206231113, 804382493397857608106580, 1048252368437790381764, 33553263224593807718018, 460734122396907746746255, 30993741977762177549238, 229940485032450097125634, 822502888051781018169395, 23796449069247089215808, 19488449277013029222457, 568720746875876208617683, 437063321447372212418231, 98216996323621481227062, 157503543396363450304830, 180498694639946897981123, 1052665076084159370903178, 912055327787722353278954, 12306807025037963842532, 57239513414622213083138, 6492096868710082807, 12054917433107614905309, 807426169094951996481746, 152984409276812513044437, 504895872603121812981049, 778944955105223314044856, 440647340141172941491053, 170046763478313105175247, 281485452149655525649130, 229518696366325269239792, 238531299904220465731835, 897208869203595064663703, 76830802967451844727166, 866513360300084563533196, 42913329224379935614785, 48211058249553448366112, 278290536597749185937911, 852697705703830087641989, 3904324299175903072003, 633994851898644585036053, 249899762287598870485053, 117663500821061980036302]

private def localReplay452_directCoeff (j : Fin 46) (i : Fin 3) : ℤ :=
  let code := localReplay452_supportWords[j.val/16]! >>> (86*(j.val%16))
  (((code >>> (2+28*i.val)) % (2^28)):ℤ)-100000000

private def localReplay452_directUpper (j : Fin 46) (i : Fin 3) : ℕ :=
  (localReplay452_directCaps[j.val]! >>> (27*i.val)) % (2^27)

private abbrev localReplay452_directValid (j : Fin 46) : Prop :=
  (∀ i : Fin 3, (localReplay452_directCoeff j i).natAbs≤100000000 ∧
    (localReplay452_directCoeff j i).natAbs^31≤(100000000:ℕ)^10*(localReplay452_directUpper j i)^21) ∧
  localReplay452_directUpper j 0 + localReplay452_directUpper j 1 + localReplay452_directUpper j 2≤100000000

private def localReplay452_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤46) (j : Fin n) :
    Fin 46 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay452_supportThrough32 : ∀ j : Fin 32,localReplay452_directValid (localReplay452_supportIndex 0 (by decide) j) := by
  decide +kernel

private theorem localReplay452_supportThrough46 : ∀ j : Fin 14,localReplay452_directValid (localReplay452_supportIndex 32 (by decide) j) := by
  decide +kernel

private theorem localReplay452_support_checked : ∀ j,localReplay452_directValid j := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay452_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay452_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h46 : j.val<46
  · let offset : Fin 14 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay452_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay452_supportThrough46 offset
    rwa [atIndex] at valid
  omega

private def localReplay452_packedTree0 : ScopedClippedTree 46 12 :=
  .split 0 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1249887528905627441574938748134126847885444547183081603603516656001457937780264902425443085519825896164423432781875299498105688505800451527571183875411772846451547799081785644913105184613614087720155115156909607630801696554984565486429992912728320 (-13860902964315963877/3906250000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1467985752431134239031238609038985098963502797112215004682394024103541324458583485328534363823724379015715717807795502791805099431511479952123750718646531754504015625818649964250593339057725019204258951060275693446054926639577900315119412681163011 (-1352898718921334682215546753/381325250000000000000000000:ℚ) true))

private theorem localReplay452_packedTree0OK : localReplay452_packedTree0.check localReplay452_model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def localReplay452_packedTree1 : ScopedClippedTree 46 12 :=
  .split 0 false
  (.split 1 true
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 820892146738153438786435724561435751239172809161837541524153812780769105011528283914144601523425207108666929499746476208277910007635309593234400143938753536568018784591094781758847567867475175748516432210443639493454927341527553835777044939407616 (-70885213984430161317/20000000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1223494433809170798708381434454188865438599712756757608687040890052531605097685066982659526313634934897056259622585841124634418932239022214595477634937338995442347672588276586934502448393195077591184585210534557415047921174019301856304530731114624 (-110090255469789933/31250000000000000:ℚ) true)))
  (.split 1 true
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 975063673097806863731672331079189020538064363693921925873351142945243277132245981527523330254965317238401912713622249484100608766687771600448923209141587298956714851693409474283230020265004980280190615253673477078701694905331151411729199392698627 (-174730539356606877601/50000000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1400810794546939473244927269205885582264009877405733833091857254455974748654450808919755378162804974931013514278077473023540749411994556627058018858682271822427904212645246627948775890815898146857410489593239954239493370696114346065231364952019203 (-1754127985159194014783/500000000000000000000:ℚ) true)))

private theorem localReplay452_packedTree1OK : localReplay452_packedTree1.check localReplay452_model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true true).bisect 1 false true).bisect 1 false false)=true := by
  decide +kernel

private def localReplay452_packedTree2 : ScopedClippedTree 46 12 :=
  .split 1 true
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 536716556969806716013144489673543095678863169776131845955182426991695208650611627089889354845345028938331883223427976633429499974843124168675744276841752995881892876788276912071966890204565363162762739129243595605190928094592067298343199018610952 (-1768867622250084881109/500000000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 805748096177689944780397377155984452972991013465181716398513795011039592956183161702977521786346588247193226006004377055240666745313012367000835836176320943760393577308648854857034851402054057617048575551096440992212788715965560287237530164265224 (-35566878031057441623/10000000000000000000:ℚ) true))

private theorem localReplay452_packedTree2OK : localReplay452_packedTree2.check localReplay452_model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true true).bisect 1 false true).bisect 1 false true)=true := by
  decide +kernel

private def localReplay452_packedTree3 : ScopedClippedTree 46 12 :=
  .split 1 false localReplay452_packedTree1 localReplay452_packedTree2

private theorem localReplay452_packedTree3OK : localReplay452_packedTree3.check localReplay452_model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay452_packedTree1OK,localReplay452_packedTree2OK⟩

private def localReplay452_packedTree4 : ScopedClippedTree 46 12 :=
  .split 1 false localReplay452_packedTree0 localReplay452_packedTree3

private theorem localReplay452_packedTree4OK : localReplay452_packedTree4.check localReplay452_model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay452_packedTree0OK,localReplay452_packedTree3OK⟩

private theorem localReplay452_tree_checked : localReplay452_tree.check localReplay452_model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true true)=true := by
  rw [show localReplay452_tree=localReplay452_packedTree4 from rfl]
  exact localReplay452_packedTree4OK

private theorem localReplay452_scoped_sound_of_rows {n ns nc : ℕ} {M : ClippedChartReplay n ns nc 0}
    {p : ℝ} {a : ℚ} {X : Matrix3} (base : ClippedRowsHold M p a X) {R : RatioRanges}
    (hR : R.Contains X M.core.orders M.core.signs) (localReplay452_tree : ScopedClippedTree ns nc)
    (banks : localReplay452_tree.BanksSound M p X R) (checking : localReplay452_tree.check M R=true) : False := by
  induction localReplay452_tree generalizing R with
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

private theorem localReplay452_numeric300Collision46ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTfblGrouped4Support16 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay452_model.core.parameters p X localReplay452_model.core.orders localReplay452_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay452_model.core.signs i (localReplay452_model.core.orders i 0))
    (bank : localReplay452_tree.BanksSound localReplay452_model p X ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true true))
    (ranges : ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true true).Contains X localReplay452_model.core.orders localReplay452_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(3 : ℝ) by norm_num).trans_le hL
  have hCore : ClippedRowsHold localReplay452_model p (3:ℚ) X := by
    refine ⟨chart,by norm_num,(by simpa using hL),localReplay452_cap_checked,mainPos,fun j => Fin.elim0 j,?_,?_⟩
    · simp only [localReplay452_model,asRow,Row.eval]
      simp
    · intro j
      apply lpSupportRow_of_norm_support
      intro x
      have h := localReplay452_support_checked j
      have power (i : Fin 3) :
          (localReplay452_directCoeff j i).natAbs^31 * (100000000:ℕ)^21 ≤
            (localReplay452_directUpper j i)^21 * (100000000:ℕ)^31 := by
        have H := Nat.mul_le_mul_right ((100000000:ℕ)^21) (h.1 i).2
        convert H using 1
        rw [show (31:ℕ)=10+21 from rfl,pow_add]
        ac_rfl
      have bound := integer_support_interval (b := (31/10:ℝ)) (m := 31) (n := 21) (D := 100000000)
        (by norm_num) (by norm_num) pPositive (by norm_num) hU (by norm_num)
        (localReplay452_directCoeff j) (localReplay452_directUpper j) (fun i => (h.1 i).1) power h.2 x
      change (∑ i : Fin 3, (((localReplay452_directCoeff j i : ℚ)/100000000 : ℚ) : ℝ)*x i) ≤ lpNorm p x
      norm_num only [Nat.cast_ofNat] at bound
      simpa only [Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat] using bound
  exact localReplay452_scoped_sound_of_rows hCore ranges localReplay452_tree bank localReplay452_tree_checked

theorem exclude300Collision46ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTfblGrouped4Support16 {p : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
    (ordered : OrderedChart p (localReplay452_model.core.parameters.k:ℝ) (localReplay452_model.core.parameters.A:ℝ)
      (localReplay452_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay452_model.core.orders localReplay452_model.core.signs)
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
    (region : ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true true).Contains (pairOrbitRow P) localReplay452_model.core.orders localReplay452_model.core.signs) : False := by
  have hA : (localReplay452_model.core.parameters.A:ℝ)<3 := by
    change (((2525301/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<localReplay452_model.core.parameters.k := by
    change (1:ℝ)<(((27331/25000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<localReplay452_model.core.parameters.d := by
    change (0:ℝ)<(((693361/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay452_model.core.parameters.firstTail:ℝ)=(251984209979/200000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)=(251984209979/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay452_model.core.parameters.firstTail:ℝ)+(localReplay452_model.core.parameters.secondTail:ℝ)=(576899828123/400000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)+(((14586281633/80000000000:ℚ):ℚ):ℝ)=(576899828123/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (3 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(251984209979/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(3:ℚ)) ⟨251984209979, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(576899828123/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(3:ℚ)) ⟨576899828123, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay452_model.core.signs i (localReplay452_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply localReplay452_numeric300Collision46ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTfblGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
  · constructor
    · exact fun _ j => Fin.elim0 j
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
        · exact fun _ j => Fin.elim0 j
        · exact fun _ j => Fin.elim0 j
      · constructor
        · exact fun _ j => Fin.elim0 j
        · exact fun _ j => Fin.elim0 j
    · constructor
      · exact fun _ j => Fin.elim0 j
      · exact fun _ j => Fin.elim0 j

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000

theorem exclude300Collision46ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportCover {p : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
    (ordered : OrderedChart p (((27331/25000:ℚ):ℚ):ℝ) (((2525301/1000000:ℚ):ℚ):ℝ)
      (((693361/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,true,false],![true,true,false]])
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
    (region : (tailRatioRanges (1:ℚ)).Contains (pairOrbitRow P) ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,true,false],![true,true,false]]) : False := by
  rcases (tailRatioRanges (1:ℚ)).covers_bisection region 1 false with region | region
  · rcases ((tailRatioRanges (1:ℚ)).bisect 1 false false).covers_bisection region 0 false with region | region
    · exact exclude300Collision46ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTeaGrouped4Support16 P hL hU ordered floor pairFloor0 pairFloor1 pairFloor2 region
    · exact exclude300Collision46ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTebGrouped4Support16 P hL hU ordered floor pairFloor0 pairFloor1 pairFloor2 region
  · rcases ((tailRatioRanges (1:ℚ)).bisect 1 false true).covers_bisection region 0 false with region | region
    · rcases (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).covers_bisection region 2 true with region | region
      · exact exclude300Collision46ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTfakGrouped4Support16 P hL hU ordered floor pairFloor0 pairFloor1 pairFloor2 region
      · rcases ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true true).covers_bisection region 1 false with region | region
        · rcases (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false false).covers_bisection region 1 true with region | region
          · rcases ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 1 true false).covers_bisection region 1 false with region | region
            · exact exclude300Collision46ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTfalegeGrouped4Support16 P hL hU ordered floor pairFloor0 pairFloor1 pairFloor2 region
            · exact exclude300Collision46ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTfalegfGrouped4Support16 P hL hU ordered floor pairFloor0 pairFloor1 pairFloor2 region
          · exact exclude300Collision46ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTfalehGrouped4Support16 P hL hU ordered floor pairFloor0 pairFloor1 pairFloor2 region
        · exact exclude300Collision46ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTfalfGrouped4Support16 P hL hU ordered floor pairFloor0 pairFloor1 pairFloor2 region
    · rcases (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).covers_bisection region 2 true with region | region
      · exact exclude300Collision46ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTfbkGrouped4Support16 P hL hU ordered floor pairFloor0 pairFloor1 pairFloor2 region
      · exact exclude300Collision46ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTfblGrouped4Support16 P hL hU ordered floor pairFloor0 pairFloor1 pairFloor2 region

end HlawkaSchatten.MiddlePrimal
end

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6
open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal.PortableBridgePair46

set_option autoImplicit false

def indices : Fin 1 → Fin 409 := ![46]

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
      (representativePattern (46 : Fin 409)).1 (representativePattern (46 : Fin 409)).2 at fixed
    change (tailRatioRanges (1 : ℚ)).Contains (pairOrbitRow P) (representativePattern (46 : Fin 409)).1 (representativePattern (46 : Fin 409)).2 at ranges
    have pattern : representativePattern (46 : Fin 409) = (![![0,1,2],![0,1,2],![1,0,2]], ![![true,true,true],![true,true,false],![true,true,false]]) := by decide +kernel
    rw [pattern] at fixed ranges
    exact exclude300Collision46ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportCover P ha hb
      (by simpa only [Rat.cast_div, Rat.cast_ofNat] using fixed) floor pairFloor0 pairFloor1 pairFloor2 ranges

end HlawkaSchatten.MiddlePrimal.PortableBridgePair46

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal

theorem solution (p : ℝ) (ha : 3 ≤ p) (hb : p ≤ 31/10) (j : Fin 1) :
    Lower300Adverse p ((![46] : Fin 1 → Fin 409) j) := by
  intro κ P _ state chart
  exact PortableBridgePair46.exclude j ha hb state chart

#print axioms solution
