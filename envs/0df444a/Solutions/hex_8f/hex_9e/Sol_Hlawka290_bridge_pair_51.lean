-- Prove2me | solution 1 for Hlawka290.bridge_pair_51
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-05T18:07:52.436974+00:00
-- url     : https://prove2.me/submissions/ddf8495e-862b-4a85-8a93-1e9dccb75958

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

private def localReplay454_supportWords : Array ℕ := #[653981014117423343351116055358704635564798975309532431591529918573159496966860408888118618117832987354980358124591034770861740317626828257498440186230157857824468456163372524793284255647355631761898192222903599761378600966611115646258810188071189795440341293896148795751746607900495907385998390708180203477121075891105634822698346659201510758671169324163559723263823831576915103114864188617642177363143641963157604,
  268818129053036213573805363597381017239709361186870542857048873376487180624325284393206658932067864342763574627715429735391188472419389991920735760822629292018852508152931744203084371235935399800800132148796736559305676705291644071173285616567198447517539157168256469729627970795304261250662188691377242717415879384687170717659321536358493891054677928232215338342533919557740433860185680887675742602736636725264764,
  615021019068495680744076341307434702605002609870094819250598172381963693692644585610258576801984525883102934107423535428718042638901275461546436668171436557099964477860581637177696831188230616406085991312700227903656089277891877586395795664995268638225977179040332308195476728388704479029345247526092626103277339361245094407450523522362170061514532113962014432448574254966151151023495817189532402478472902280966825,
  16273550936855692670153371255367329060389059082360044477305455937343099554736046087228074237812946508649194812030166296299835397960933109031033690600843707071353133588108423660554152440355021172044614139627238130779603160298895792462]

private def localReplay454_model : ClippedChartReplay 64 57 9 0 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![0,1,2],![1,2,0]],![![true,true,true],![true,true,false],![false,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (31/21:ℚ) localReplay454_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(51814396473/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(9434026652953/10000000000000:ℚ),(617787743521/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(9703209677687/10000000000000:ℚ),(348604718787/2500000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2050406932893/2500000000000:ℚ),(2198791383689/5000000000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7792179692861/10000000000000:ℚ),(1630149639/3125000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8711550119403/10000000000000:ℚ),(844434497929/2500000000000:ℚ),(1017316715621/7500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(718178295591/1000000000000:ℚ),(1058091317/1953125000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2599210498949/10000000000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def localReplay454_tree : ScopedClippedTree 57 9 :=
  .split 0 false
  (.split 2 false
  (.split 1 false
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 482859212770887595538323735325125470837971642470990673262783229719286854736265978028844810030386516530655159802585026399739296061784828833574212100881314873144602837982224795729966930758987944610401753487694361138014369689437021952157699518759042 (-352753814968397047863/100000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2072082907089788821565598971859150534614489447934217541576106202859075976907561542143060697635651388790234430374532351238145727839229656174425062072116203519501930190121996744517725850115262389232368257771750667368023342888168399822934518383890690 (-1343726880741889431017128161/381325250000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1228122556764216989786936397281687773584078781426518441144310633094729292861394537934762813993884777315872134253766940700848914260713927236885567835559260958966282154703603838294263016024478026326901205795837756072790941729545886850133596195221633 (-220360374187598421183/62500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1510107443322047822349229022056863544833175003908822918821351011298453874159443951434730616431194863924938282301386150140908382063880010873756019087094450348613428031178920056275740772358571073043134605102699993112437496247043709398999052376211715 (-271006506477421530704556819/76265050000000000000000000:ℚ) true))))
  (.split 1 false
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 199598339138689331511113678871948417237675594410156432638150001868342954506534541155608787344893036452672610416562917339577135441215470093886294596175241944435449222045644543574903816398188022081684598207361099407482821094133246699284727059054848 (-1345493014119141212558984493/381325250000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1081213123248321571632562306049077742549977124133976612875886777277534611956791779197444517688662083567380530327057487507713086888800283311895312334893740488146137957542250654755436088713622893769090346675819525325272097447190462265199390616084739 (-2689061074257553726340004933/762650500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(948928811/7626505000:ℚ),(-6677576189/7626505000:ℚ),(948928811/7626505000:ℚ),(0:ℚ),(-1/5:ℚ),(0:ℚ),(1016801/7626505:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 732420358210212243597612881608260846127900431660218015378338164472934978707207302978746524616380542713820974532814249995482239757822066388490410991181845557161098012602840922234482134037437224055581705254689780912822921367298530951885602737033345 (-336117750045291190789627017/95331312500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 744455212618962223585187998588004729741145564205217425725261757129399623382361794262912098174827890858028998263067650310045343806162098173582181170985231758185395565602591554734641730713741461193150560330328826444416462494877154050790163812843779 (-142739121812949853984264401/40139500000000000000000000:ℚ) true)))))
  (.split 0 false
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3024237886570778449568744327845599101205731781553607505215864927170748431253545274771340925848076324332413110262389356285648497002675476904927456762997703173354429364035298983071971866837631457814226680374156773060728600869091148688883196824736005 (-222129621370472784717/62500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2312422839741725267208679133092134691794977422011323397928194978593630371107631535734549864049478810225739688624185160624565633736842985874575981756169088085988665474330605457504448289303077034227670632299627397118742659072475617783095030284058886 (-1778691214577431604859/500000000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2465355469857295339868185221406797977243179339126369815543546672351806480967214539910928272332786684474222358202037447136544765564627485840749061403343359392367035313860978023416930700263221701368974417337079368977563703145981706416367526374375687 (-13511000787731087271971841/3813252500000000000000000:ℚ) true)))

private theorem localReplay454_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay454_model.capPower j) (localReplay454_model.caps j) (3:ℚ) := by
  decide +kernel

private def localReplay454_directCaps : Array ℕ := #[313279894743626396293969, 173062897461060312236063, 15031155328865836237169, 5422523069331693495, 44099896738700855691, 164476604691410935873980, 167216972986659475816855, 173488919957546360452931, 53520802811311489641, 98612342995078200355783, 68841153936388693126870, 36479781999664351902, 18089124060553765, 160442784578198587836498, 790526284053556221656, 31473545232776629178660, 217722158286003345817601, 17272866979839975746692, 143089642216452575933, 15744856393361321599, 950774775512425518271961, 94644905422301725575639, 218172561338356801058, 1070649355704704602226682, 73985502299420362170, 943071816625108844768, 200554454429462179671767, 158632481556630067701736, 154020002908742307731844, 562644309515892234073, 178054417668129819253, 770370825902406461260761, 88522513800753262737585, 130121939229938066024377, 981434200670800244406118, 136331214188684474747572, 1389559825560333340426, 40928968147346186839, 33669887428271723119, 3893448823651696038, 3660286764106502334890, 2985106736290556165478, 631441338004065250146, 959560343581847237703229, 186143611120495572462, 911287862529228005241596, 110316934355504017, 72196371961552869410, 593214826328640433772, 330306202964092714436296, 10898195350966351844067, 75070209486686197611, 21618030235416026491, 951899665001480162201067, 770290672729259410534, 476330500712038009019137, 766125047709312260476214]

private def localReplay454_directCoeff (j : Fin 57) (i : Fin 3) : ℤ :=
  let code := localReplay454_supportWords[j.val/16]! >>> (86*(j.val%16))
  (((code >>> (2+28*i.val)) % (2^28)):ℤ)-100000000

private def localReplay454_directUpper (j : Fin 57) (i : Fin 3) : ℕ :=
  (localReplay454_directCaps[j.val]! >>> (27*i.val)) % (2^27)

private abbrev localReplay454_directValid (j : Fin 57) : Prop :=
  (∀ i : Fin 3, (localReplay454_directCoeff j i).natAbs≤100000000 ∧
    (localReplay454_directCoeff j i).natAbs^31≤(100000000:ℕ)^10*(localReplay454_directUpper j i)^21) ∧
  localReplay454_directUpper j 0 + localReplay454_directUpper j 1 + localReplay454_directUpper j 2≤100000000

private def localReplay454_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤57) (j : Fin n) :
    Fin 57 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay454_supportThrough32 : ∀ j : Fin 32,localReplay454_directValid (localReplay454_supportIndex 0 (by decide) j) := by
  decide +kernel

private theorem localReplay454_supportThrough57 : ∀ j : Fin 25,localReplay454_directValid (localReplay454_supportIndex 32 (by decide) j) := by
  decide +kernel

private theorem localReplay454_support_checked : ∀ j,localReplay454_directValid j := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay454_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay454_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h57 : j.val<57
  · let offset : Fin 25 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay454_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay454_supportThrough57 offset
    rwa [atIndex] at valid
  omega

private def localReplay454_packedTree0 : ScopedClippedTree 57 9 :=
  .split 1 false
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 482859212770887595538323735325125470837971642470990673262783229719286854736265978028844810030386516530655159802585026399739296061784828833574212100881314873144602837982224795729966930758987944610401753487694361138014369689437021952157699518759042 (-352753814968397047863/100000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2072082907089788821565598971859150534614489447934217541576106202859075976907561542143060697635651388790234430374532351238145727839229656174425062072116203519501930190121996744517725850115262389232368257771750667368023342888168399822934518383890690 (-1343726880741889431017128161/381325250000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1228122556764216989786936397281687773584078781426518441144310633094729292861394537934762813993884777315872134253766940700848914260713927236885567835559260958966282154703603838294263016024478026326901205795837756072790941729545886850133596195221633 (-220360374187598421183/62500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1510107443322047822349229022056863544833175003908822918821351011298453874159443951434730616431194863924938282301386150140908382063880010873756019087094450348613428031178920056275740772358571073043134605102699993112437496247043709398999052376211715 (-271006506477421530704556819/76265050000000000000000000:ℚ) true)))

private theorem localReplay454_packedTree0OK : localReplay454_packedTree0.check localReplay454_model ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 2 false false)=true := by
  decide +kernel

private def localReplay454_packedTree1 : ScopedClippedTree 57 9 :=
  .split 1 false
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 199598339138689331511113678871948417237675594410156432638150001868342954506534541155608787344893036452672610416562917339577135441215470093886294596175241944435449222045644543574903816398188022081684598207361099407482821094133246699284727059054848 (-1345493014119141212558984493/381325250000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1081213123248321571632562306049077742549977124133976612875886777277534611956791779197444517688662083567380530327057487507713086888800283311895312334893740488146137957542250654755436088713622893769090346675819525325272097447190462265199390616084739 (-2689061074257553726340004933/762650500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(948928811/7626505000:ℚ),(-6677576189/7626505000:ℚ),(948928811/7626505000:ℚ),(0:ℚ),(-1/5:ℚ),(0:ℚ),(1016801/7626505:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 732420358210212243597612881608260846127900431660218015378338164472934978707207302978746524616380542713820974532814249995482239757822066388490410991181845557161098012602840922234482134037437224055581705254689780912822921367298530951885602737033345 (-336117750045291190789627017/95331312500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 744455212618962223585187998588004729741145564205217425725261757129399623382361794262912098174827890858028998263067650310045343806162098173582181170985231758185395565602591554734641730713741461193150560330328826444416462494877154050790163812843779 (-142739121812949853984264401/40139500000000000000000000:ℚ) true)))

private theorem localReplay454_packedTree1OK : localReplay454_packedTree1.check localReplay454_model ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 2 false true)=true := by
  decide +kernel

private def localReplay454_packedTree2 : ScopedClippedTree 57 9 :=
  .split 2 false localReplay454_packedTree0 localReplay454_packedTree1

private theorem localReplay454_packedTree2OK : localReplay454_packedTree2.check localReplay454_model (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay454_packedTree0OK,localReplay454_packedTree1OK⟩

private def localReplay454_packedTree3 : ScopedClippedTree 57 9 :=
  .split 0 false
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3024237886570778449568744327845599101205731781553607505215864927170748431253545274771340925848076324332413110262389356285648497002675476904927456762997703173354429364035298983071971866837631457814226680374156773060728600869091148688883196824736005 (-222129621370472784717/62500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2312422839741725267208679133092134691794977422011323397928194978593630371107631535734549864049478810225739688624185160624565633736842985874575981756169088085988665474330605457504448289303077034227670632299627397118742659072475617783095030284058886 (-1778691214577431604859/500000000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2465355469857295339868185221406797977243179339126369815543546672351806480967214539910928272332786684474222358202037447136544765564627485840749061403343359392367035313860978023416930700263221701368974417337079368977563703145981706416367526374375687 (-13511000787731087271971841/3813252500000000000000000:ℚ) true))

private theorem localReplay454_packedTree3OK : localReplay454_packedTree3.check localReplay454_model (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true)=true := by
  decide +kernel

private def localReplay454_packedTree4 : ScopedClippedTree 57 9 :=
  .split 0 false localReplay454_packedTree2 localReplay454_packedTree3

private theorem localReplay454_packedTree4OK : localReplay454_packedTree4.check localReplay454_model ((tailRatioRanges (1:ℚ)).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay454_packedTree2OK,localReplay454_packedTree3OK⟩

private theorem localReplay454_tree_checked : localReplay454_tree.check localReplay454_model ((tailRatioRanges (1:ℚ)).bisect 1 false false)=true := by
  rw [show localReplay454_tree=localReplay454_packedTree4 from rfl]
  exact localReplay454_packedTree4OK

private theorem localReplay454_scoped_sound_of_rows {n ns nc : ℕ} {M : ClippedChartReplay n ns nc 0}
    {p : ℝ} {a : ℚ} {X : Matrix3} (base : ClippedRowsHold M p a X) {R : RatioRanges}
    (hR : R.Contains X M.core.orders M.core.signs) (localReplay454_tree : ScopedClippedTree ns nc)
    (banks : localReplay454_tree.BanksSound M p X R) (checking : localReplay454_tree.check M R=true) : False := by
  induction localReplay454_tree generalizing R with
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

private theorem localReplay454_numeric300Collision51ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTeGrouped4Support16 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay454_model.core.parameters p X localReplay454_model.core.orders localReplay454_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay454_model.core.signs i (localReplay454_model.core.orders i 0))
    (bank : localReplay454_tree.BanksSound localReplay454_model p X ((tailRatioRanges (1:ℚ)).bisect 1 false false))
    (ranges : ((tailRatioRanges (1:ℚ)).bisect 1 false false).Contains X localReplay454_model.core.orders localReplay454_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(3 : ℝ) by norm_num).trans_le hL
  have hCore : ClippedRowsHold localReplay454_model p (3:ℚ) X := by
    refine ⟨chart,by norm_num,(by simpa using hL),localReplay454_cap_checked,mainPos,fun j => Fin.elim0 j,?_,?_⟩
    · simp only [localReplay454_model,asRow,Row.eval]
      simp
    · intro j
      apply lpSupportRow_of_norm_support
      intro x
      have h := localReplay454_support_checked j
      have power (i : Fin 3) :
          (localReplay454_directCoeff j i).natAbs^31 * (100000000:ℕ)^21 ≤
            (localReplay454_directUpper j i)^21 * (100000000:ℕ)^31 := by
        have H := Nat.mul_le_mul_right ((100000000:ℕ)^21) (h.1 i).2
        convert H using 1
        rw [show (31:ℕ)=10+21 from rfl,pow_add]
        ac_rfl
      have bound := integer_support_interval (b := (31/10:ℝ)) (m := 31) (n := 21) (D := 100000000)
        (by norm_num) (by norm_num) pPositive (by norm_num) hU (by norm_num)
        (localReplay454_directCoeff j) (localReplay454_directUpper j) (fun i => (h.1 i).1) power h.2 x
      change (∑ i : Fin 3, (((localReplay454_directCoeff j i : ℚ)/100000000 : ℚ) : ℝ)*x i) ≤ lpNorm p x
      norm_num only [Nat.cast_ofNat] at bound
      simpa only [Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat] using bound
  exact localReplay454_scoped_sound_of_rows hCore ranges localReplay454_tree bank localReplay454_tree_checked

theorem exclude300Collision51ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTeGrouped4Support16 {p : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
    (ordered : OrderedChart p (localReplay454_model.core.parameters.k:ℝ) (localReplay454_model.core.parameters.A:ℝ)
      (localReplay454_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay454_model.core.orders localReplay454_model.core.signs)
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
    (region : ((tailRatioRanges (1:ℚ)).bisect 1 false false).Contains (pairOrbitRow P) localReplay454_model.core.orders localReplay454_model.core.signs) : False := by
  have hA : (localReplay454_model.core.parameters.A:ℝ)<3 := by
    change (((2525301/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<localReplay454_model.core.parameters.k := by
    change (1:ℝ)<(((27331/25000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<localReplay454_model.core.parameters.d := by
    change (0:ℝ)<(((693361/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay454_model.core.parameters.firstTail:ℝ)=(251984209979/200000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)=(251984209979/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay454_model.core.parameters.firstTail:ℝ)+(localReplay454_model.core.parameters.secondTail:ℝ)=(576899828123/400000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)+(((14586281633/80000000000:ℚ):ℚ):ℝ)=(576899828123/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (3 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(251984209979/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(3:ℚ)) ⟨251984209979, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(576899828123/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(3:ℚ)) ⟨576899828123, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay454_model.core.signs i (localReplay454_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply localReplay454_numeric300Collision51ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTeGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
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

private def localReplay455_supportWords : Array ℕ := #[295252628103809090166390274618284260668204769322792169003538679050262353752864369958282364200827779092618787977607621873032223569760375412188868888604726524671801871008094289580052625798670313582075174062037207320855013933438677883052161235557938390763403598577793107870736311400157666057954372012429306325059481121185040415827244527042001872527776317405324721317337306567776981470417601604421293427537815963481296,
  563149262998360805636392492261932417993616726808436940862928188201435498141865395184014123248725007549947678408764332410360279562641365314721315586296765803082205180429719403938491317368165663545860452675955545311444619121237431145241350737277330717776988879405824893568157076937933416625410528924576840676585398786138914153623068185282664632712862199496136225183298408961768676342556265599080450940672967544545146,
  6246400174865886123708440396779680451052205670190963513115391980017041962138472607955747602730355103486829019830533029784421092284130539463603317133848941690905052539895823795612375]

private def localReplay455_model : ClippedChartReplay 64 39 11 0 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![0,1,2],![1,2,0]],![![true,true,true],![true,true,false],![false,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (31/21:ℚ) localReplay455_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(5/8:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8191850494029/10000000000000:ℚ),(138035538827/312500000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(5/8:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8980833331541/10000000000000:ℚ),(35489644593/125000000000:ℚ),(661938628003/6250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2599210498949/10000000000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(5/8:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7192673491109/10000000000000:ℚ),(1781321035041/3125000000000:ℚ),(661938628003/6250000000000:ℚ)⟩⟩,⟨⟨(5/8:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2076906325299/2500000000000:ℚ),(489538051999/1250000000000:ℚ),(1017316715621/7500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2050406932893/2500000000000:ℚ),(2198791383689/5000000000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(718178295591/1000000000000:ℚ),(1058091317/1953125000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(7/8:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(6180101674739/10000000000000:ℚ),(5064751938451/7500000000000:ℚ),(1017316715621/7500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(7/8:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3764912803551/5000000000000:ℚ),(154792833587/312500000000:ℚ),(282364698057/1750000000000:ℚ)⟩⟩,⟨⟨(7/8:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3358863043827/5000000000000:ℚ),(183796387853/312500000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(2441406250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2441406250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(6699218750001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(6699218750001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(6699218750001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def localReplay455_tree : ScopedClippedTree 39 11 :=
  .split 1 false
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1240923347237081370922216992673666400726555776516486733679506703549477997665329728373188979290681848843473112981301421686371785764458427536647361537701675909526208081370662834687274737419433728032150172507539173024272106751395130720249390157615234 (-889856572409662324689/250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3067294558110452181086046170180953275081260001207486868918860148265008284169332795598634120162382549047609174362133996810869293537717075685199152987046741600623584874995030173643893520867134602741003141566661007205534294210802967302023818568482946 (-1766404652278555878451/500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1500409988441336076443113698069108320523997506750224094008404961908472470250612296547134397760999115408430867419708374941184170957730151335238421270222962173276755801384158843166745093990026820321900195183819017785121445441468549487742089012150402 (-2696182644795268160763216473/762650500000000000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3082203404880567256426131715623738393649602058324053435904473837506824225529281870079830811577866021552048863264902244819735259196863395358007104908209962175792076936517198826975967217760739194079307254812469335291787994613356480796491276311171202 (-70999616792164721571/20000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2252625466795021502524605358512662799038617683782817050649381298277193095738130347982662334249509943325494383363896079052048496016414482190508397353308197215871667725952432828331161827625934790563511949756708104461641188499084855062267669310931074 (-1239592659619545731221/350000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2895654448846397942962604664582472334190377455970623848055487302617305785789875033947824553063989156877497569801486995673466263919829109319546256858124041577375071156589559997550528377080372741773741851473646199177582610982433230378972387937468546 (-2712114394550444222909923647/762650500000000000000000000:ℚ) true))))

private theorem localReplay455_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay455_model.capPower j) (localReplay455_model.caps j) (3:ℚ) := by
  decide +kernel

private def localReplay455_directCaps : Array ℕ := #[467922479919764773312825, 169642082854263179890, 460105383912533910123196, 451435144046719808597163, 2908715408130248463643, 98261728695349458908880, 104826225884890638501, 313279894743626396293969, 102410498975522834160920, 64409123151735406446451, 144656233495507501930, 147493872208614928563106, 6836107711989395225829, 790526284053556221656, 790724826290772892918518, 684982451519606103841951, 1830245353920185354587, 700701470133006457769332, 14999890310348001615460, 13726399119296996119302, 11918005661551041981560, 10898195350966351844067, 315085783679561972935825, 311001084353803177630, 255369439072245104424119, 337608251733732429949, 3183455892436261912241, 20372613677896747939148, 33262150834617175867228, 975580615584203317395729, 660996928607782078832507, 46015193543057839347724, 35784257841966290390230, 648421058831780122326313, 708834340160448228500636, 54086165582696031353668, 634039624424173045667654, 641775237862348892777056, 2073277620936075095531]

private def localReplay455_directCoeff (j : Fin 39) (i : Fin 3) : ℤ :=
  let code := localReplay455_supportWords[j.val/16]! >>> (86*(j.val%16))
  (((code >>> (2+28*i.val)) % (2^28)):ℤ)-100000000

private def localReplay455_directUpper (j : Fin 39) (i : Fin 3) : ℕ :=
  (localReplay455_directCaps[j.val]! >>> (27*i.val)) % (2^27)

private abbrev localReplay455_directValid (j : Fin 39) : Prop :=
  (∀ i : Fin 3, (localReplay455_directCoeff j i).natAbs≤100000000 ∧
    (localReplay455_directCoeff j i).natAbs^31≤(100000000:ℕ)^10*(localReplay455_directUpper j i)^21) ∧
  localReplay455_directUpper j 0 + localReplay455_directUpper j 1 + localReplay455_directUpper j 2≤100000000

private def localReplay455_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤39) (j : Fin n) :
    Fin 39 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay455_supportThrough32 : ∀ j : Fin 32,localReplay455_directValid (localReplay455_supportIndex 0 (by decide) j) := by
  decide +kernel

private theorem localReplay455_supportThrough39 : ∀ j : Fin 7,localReplay455_directValid (localReplay455_supportIndex 32 (by decide) j) := by
  decide +kernel

private theorem localReplay455_support_checked : ∀ j,localReplay455_directValid j := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay455_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay455_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h39 : j.val<39
  · let offset : Fin 7 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay455_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay455_supportThrough39 offset
    rwa [atIndex] at valid
  omega

private def localReplay455_packedTree0 : ScopedClippedTree 39 11 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1240923347237081370922216992673666400726555776516486733679506703549477997665329728373188979290681848843473112981301421686371785764458427536647361537701675909526208081370662834687274737419433728032150172507539173024272106751395130720249390157615234 (-889856572409662324689/250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3067294558110452181086046170180953275081260001207486868918860148265008284169332795598634120162382549047609174362133996810869293537717075685199152987046741600623584874995030173643893520867134602741003141566661007205534294210802967302023818568482946 (-1766404652278555878451/500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1500409988441336076443113698069108320523997506750224094008404961908472470250612296547134397760999115408430867419708374941184170957730151335238421270222962173276755801384158843166745093990026820321900195183819017785121445441468549487742089012150402 (-2696182644795268160763216473/762650500000000000000000000:ℚ) true)))

private theorem localReplay455_packedTree0OK : localReplay455_packedTree0.check localReplay455_model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 false false)=true := by
  decide +kernel

private def localReplay455_packedTree1 : ScopedClippedTree 39 11 :=
  .split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3082203404880567256426131715623738393649602058324053435904473837506824225529281870079830811577866021552048863264902244819735259196863395358007104908209962175792076936517198826975967217760739194079307254812469335291787994613356480796491276311171202 (-70999616792164721571/20000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2252625466795021502524605358512662799038617683782817050649381298277193095738130347982662334249509943325494383363896079052048496016414482190508397353308197215871667725952432828331161827625934790563511949756708104461641188499084855062267669310931074 (-1239592659619545731221/350000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2895654448846397942962604664582472334190377455970623848055487302617305785789875033947824553063989156877497569801486995673466263919829109319546256858124041577375071156589559997550528377080372741773741851473646199177582610982433230378972387937468546 (-2712114394550444222909923647/762650500000000000000000000:ℚ) true)))

private theorem localReplay455_packedTree1OK : localReplay455_packedTree1.check localReplay455_model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private def localReplay455_packedTree2 : ScopedClippedTree 39 11 :=
  .split 1 false localReplay455_packedTree0 localReplay455_packedTree1

private theorem localReplay455_packedTree2OK : localReplay455_packedTree2.check localReplay455_model (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay455_packedTree0OK,localReplay455_packedTree1OK⟩

private theorem localReplay455_tree_checked : localReplay455_tree.check localReplay455_model (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false)=true := by
  rw [show localReplay455_tree=localReplay455_packedTree2 from rfl]
  exact localReplay455_packedTree2OK

private theorem localReplay455_scoped_sound_of_rows {n ns nc : ℕ} {M : ClippedChartReplay n ns nc 0}
    {p : ℝ} {a : ℚ} {X : Matrix3} (base : ClippedRowsHold M p a X) {R : RatioRanges}
    (hR : R.Contains X M.core.orders M.core.signs) (localReplay455_tree : ScopedClippedTree ns nc)
    (banks : localReplay455_tree.BanksSound M p X R) (checking : localReplay455_tree.check M R=true) : False := by
  induction localReplay455_tree generalizing R with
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

private theorem localReplay455_numeric300Collision51ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTfaGrouped4Support16 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay455_model.core.parameters p X localReplay455_model.core.orders localReplay455_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay455_model.core.signs i (localReplay455_model.core.orders i 0))
    (bank : localReplay455_tree.BanksSound localReplay455_model p X (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false))
    (ranges : (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).Contains X localReplay455_model.core.orders localReplay455_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(3 : ℝ) by norm_num).trans_le hL
  have hCore : ClippedRowsHold localReplay455_model p (3:ℚ) X := by
    refine ⟨chart,by norm_num,(by simpa using hL),localReplay455_cap_checked,mainPos,fun j => Fin.elim0 j,?_,?_⟩
    · simp only [localReplay455_model,asRow,Row.eval]
      simp
    · intro j
      apply lpSupportRow_of_norm_support
      intro x
      have h := localReplay455_support_checked j
      have power (i : Fin 3) :
          (localReplay455_directCoeff j i).natAbs^31 * (100000000:ℕ)^21 ≤
            (localReplay455_directUpper j i)^21 * (100000000:ℕ)^31 := by
        have H := Nat.mul_le_mul_right ((100000000:ℕ)^21) (h.1 i).2
        convert H using 1
        rw [show (31:ℕ)=10+21 from rfl,pow_add]
        ac_rfl
      have bound := integer_support_interval (b := (31/10:ℝ)) (m := 31) (n := 21) (D := 100000000)
        (by norm_num) (by norm_num) pPositive (by norm_num) hU (by norm_num)
        (localReplay455_directCoeff j) (localReplay455_directUpper j) (fun i => (h.1 i).1) power h.2 x
      change (∑ i : Fin 3, (((localReplay455_directCoeff j i : ℚ)/100000000 : ℚ) : ℝ)*x i) ≤ lpNorm p x
      norm_num only [Nat.cast_ofNat] at bound
      simpa only [Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat] using bound
  exact localReplay455_scoped_sound_of_rows hCore ranges localReplay455_tree bank localReplay455_tree_checked

theorem exclude300Collision51ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTfaGrouped4Support16 {p : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
    (ordered : OrderedChart p (localReplay455_model.core.parameters.k:ℝ) (localReplay455_model.core.parameters.A:ℝ)
      (localReplay455_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay455_model.core.orders localReplay455_model.core.signs)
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
    (region : (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).Contains (pairOrbitRow P) localReplay455_model.core.orders localReplay455_model.core.signs) : False := by
  have hA : (localReplay455_model.core.parameters.A:ℝ)<3 := by
    change (((2525301/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<localReplay455_model.core.parameters.k := by
    change (1:ℝ)<(((27331/25000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<localReplay455_model.core.parameters.d := by
    change (0:ℝ)<(((693361/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay455_model.core.parameters.firstTail:ℝ)=(251984209979/200000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)=(251984209979/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay455_model.core.parameters.firstTail:ℝ)+(localReplay455_model.core.parameters.secondTail:ℝ)=(576899828123/400000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)+(((14586281633/80000000000:ℚ):ℚ):ℝ)=(576899828123/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (3 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(251984209979/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(3:ℚ)) ⟨251984209979, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(576899828123/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(3:ℚ)) ⟨576899828123, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay455_model.core.signs i (localReplay455_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply localReplay455_numeric300Collision51ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTfaGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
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

private def localReplay456_supportWords : Array ℕ := #[470431563759213278670561081756846582146119770757420229439784195871391051757879764929149533167693481091249829755932526361906804801770851832868646312331153633126753022390352969991276664098464169788506536592476242967602569844230673101028463541493233778683932470572070766130637796427885420094966150704540979864792521763609948090813245565256634110617645447450448053938095490641637851929150929239418683259232476477421379,
  506212083588570848988844341236092021320466665762282440253034753796642290334929741413748024219024331363325441915888944942233685873048859152673926064833334847058475099044174122166027819074176654969106970968624756495182802911527564908164867846316159387503505448531458133086723361740038953391460431987418603701881163811699289556468616952807747975360080100424202881747951036362633842932586965438470827102083011926553193,
  230881106629744933494675098357796078361009437245842081709511258597287340207424527933414705017414527126216041374510727123570579775526511648604790976029036074200525502237406433287621216544559823589495637142259934338283998173606139881387349933416724183301089935621013428461477062000178062008198073287031812084586971593289406736047588258526150471955211089936990708177182362482474657506870992845781982929359674122930873,
  616358691947922106028149533871918947939743739846089291836053134857959894878111507349076381599640520629974081231313413709848418852661533140996263915045684608466467032520728254339915651028354657496505773291205586835246473116722436472960428136706989577039811812270030153920231458604383483045001595483966192420443229757344817505629583419779136335778802591290904698894988713427180057387173913681564771039129231340439591,
  4616977733041261979786157407061916719149682221515205588937663026912613734106719216634765343948088927020571493900684251110204309301232345978817639491865514074386275723043440482051053447199972161863278501188196025278835530185356592008863654102921164116091645833852729371112804633075725148634401674736912061898662602568762197001051771652492975092063962130688924751875347166454398494584686679]

private def localReplay456_model : ClippedChartReplay 64 79 13 0 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![0,1,2],![1,2,0]],![![true,true,true],![true,true,false],![false,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (31/21:ℚ) localReplay456_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8711550119403/10000000000000:ℚ),(844434497929/2500000000000:ℚ),(1017316715621/7500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(5/8:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8980833331541/10000000000000:ℚ),(35489644593/125000000000:ℚ),(661938628003/6250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(5/8:ℚ),(11/16:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8475358623391/10000000000000:ℚ),(11399784689/31250000000:ℚ),(833113119761/6875000000000:ℚ)⟩⟩,⟨⟨(11/16:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4053172657281/5000000000000:ℚ),(261542358219/625000000000:ℚ),(1017316715621/7500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2050406932893/2500000000000:ℚ),(2198791383689/5000000000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(5/8:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2076906325299/2500000000000:ℚ),(489538051999/1250000000000:ℚ),(1017316715621/7500000000000:ℚ)⟩⟩,⟨⟨(5/8:ℚ),(11/16:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3712776166907/5000000000000:ℚ),(3329763227377/6250000000000:ℚ),(661938628003/6250000000000:ℚ)⟩⟩,⟨⟨(11/16:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(6913218879863/10000000000000:ℚ),(1017523093777/1718750000000:ℚ),(833113119761/6875000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(7/8:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3764912803551/5000000000000:ℚ),(154792833587/312500000000:ℚ),(282364698057/1750000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(7/8:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(6180101674739/10000000000000:ℚ),(5064751938451/7500000000000:ℚ),(1017316715621/7500000000000:ℚ)⟩⟩,⟨⟨(7/8:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5249317581059/10000000000000:ℚ),(6614707366479/8750000000000:ℚ),(282364698057/1750000000000:ℚ)⟩⟩,⟨⟨(7/8:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3358863043827/5000000000000:ℚ),(183796387853/312500000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2441406250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3249511718751/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(3249511718751/10000000000000:ℚ),(3249511718751/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(3249511718751/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3249511718751/10000000000000:ℚ),(3249511718751/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(2441406250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2441406250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3249511718751/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(3249511718751/10000000000000:ℚ),(3249511718751/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(3249511718751/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3249511718751/10000000000000:ℚ),(3249511718751/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(6699218750001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(6699218750001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(6699218750001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(6699218750001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def localReplay456_tree : ScopedClippedTree 79 13 :=
  .split 0 false
  (.split 2 false
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2462937715545955223903216839229945875836878258305364816122680413054637907686332066061481896855214340782821451302695812872777923842934578046852702679367883291652222329767333616112594744560944020545056231085926109931075460163548578220712298961305856 (-355803154385543317743/100000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2345243327718987349064286067182089081960708647012935034248562277964073115602261697653323600985616753212374538841875675017153108092491364927409451468256125774094955467809566021158632461823213022493550050226959466945388572231867464452365000545009920 (-19569689988535807159597/5500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2512320822060412013834774203161682212418131874741085119170605557322408045219287274589007888299509208285468413049739797229247957459960208986640625624909397481742361981520351850737209805867845600643276695242908470695857462304786164977079441668477058 (-678459724330687963571138979/190662625000000000000000000:ℚ) true))))
  (.split 1 false
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1010913940133008910885368134686780676060266446773040761016608400900682866992628583782008626375969697185110479339634006390169620764662133207169082758095400295249876357412635912590184558092039670264077700954166504101588891942327775368380935926874242 (-338305256998371505320603327/95331312500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1149994786094595218210318403825877850462351420464885184906023291317794820285838486318231168753838900234262789668367977698451974538439652587940053566056522331640364692111240572684557118461795302119839009201111513716097189093304360762215783518306566 (-28492570295046679229098493/8027900000000000000000000:ℚ) true)))
  (.split 1 false
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1255314954043883174097018017644317118864119849617546910733752429236195613902909755869020039040536696569766092283879210363357473405094525720211886450530103912362622436236515797033062016871696382207717400131602292309504870071574799625634475787649154 (-29756757667709955254444612049/8389155500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1270232083738176854629310562286621757394807440842662531173643649041650133939216685942148009560930166952632053717306055802931624149683529259144816646283843360253344957239479901206886454927874133781644900514800743765057160386648380891298245819367686 (-444389639004152308609/125000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1347266768885570925724060946939610082578991438482573353335165081665882479080011803723103924551821032933376119924184821264987671800832901380039737558691482275240800939730751718800041236738972925199669242777475127877846362590019420372373766993158273 (-886315578145541263521/250000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1384976891008919081337120972400657710734740202535106871558351044276961237861024088870094971185848643661161193330057259496273367754789457538098259104438961268210504330670407487408891566497737906642589180727691610562242236629387269815811320654258306 (-1356974513497919184903607209/381325250000000000000000000:ℚ) true))))))
  (.split 0 false
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2653551217080935675740308660940863467414070971487424085133548204333364111690233014704421383466269047912052867191949809431308377687706737968499893248394085672659340414910852679202696430335437374051852510565550198948884665625773053177479961306288393 (-16942667877172451852421581/4766565625000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1418568211873394443281183180265948351088216969321219722077007744836731515958393973339767019325076983721396491368816533548743454018544959592805778470291950261104271630738440440195647468699203299179352460790292317155178106878163516004191352318431498 (-177923694403271961539/50000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2654955224823027471593425654563158367722864638910970391258629402305125096472601097787052274926139837060998843632291556140247320838776937155198502892069752174573246553325148349311186764169997515504591779089198217487523148409269098288738676483035403 (-17778724274612360443/5000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1810459271447520804934909620324103032370569448978213640293891840438219265788911855776601695219994526321184419770043139645473469510836256806315210484671044620446508474837928673765597118315723665943450155447336427962042138633528411492428836416028939 (-135525299297628314591774889/38132525000000000000000000:ℚ) true))))

private theorem localReplay456_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay456_model.capPower j) (localReplay456_model.caps j) (3:ℚ) := by
  decide +kernel

private def localReplay456_directCaps : Array ℕ := #[160728368456004127990, 269293327506988591610421, 19400079056458900961233, 5605823357954657063, 286243921635351948929494, 10500479845372358872564, 354290311248836064531, 75070209486686197611, 1350847301279727668902, 22638617600470665220366, 109492213130858013, 261764299777232123597230, 257899382666524516529949, 34129011606508721200299, 606748213645244606853, 211478421749233607227533, 55306936555044266706132, 529447815982979841557, 24573298668864093542, 238136326594627172760567, 959560343581847237703229, 840194450859731122752, 78669835535326444648, 1040932281757980795388801, 138315734293781348464553, 16364598477184362647537, 955557147990738511591, 86339312424219213835687, 1697426383382420825632, 349987822954246094814, 62225135709688359837, 138692270298052927277270, 52698918147949038773886, 1199986286918308496172939, 90142638030602922881277, 712839701070779965828035, 958997159432141448264017, 184131051769158066760769, 758734320068227479411, 470231479216554876018, 107339796183896017936608, 392967916182865040439, 1939252502010390887714, 1068342557973483614209949, 228202537484490444762210, 86926870236758872555153, 163794182237626167416968, 898423132386711174374407, 3084339622088305355749, 282809781077547152290, 127112616760302580545070, 79406020883429762028368, 161529142365115066724092, 987088488007189915555167, 3499463728066566419196, 320856294560004054405, 1778260717355192468883, 384809484034359984572289, 313279894743626396293969, 17407618317823035648, 712715671285312978099833, 176521695857174566214036, 23055704876564160150918, 378628618856275588501, 17389120570408549453, 859819350140864837781, 147915137813526570822064, 2191472069260206572372, 65955844101378046537, 1257611699204176213993664, 141704543610791737160797, 640809182477727202294194, 230068359649329244765, 1137164296529398777532229, 300725764509749560, 5888648207951551507579, 1224135215857169544469, 996964398783800805, 498041506898764964206485]

private def localReplay456_directCoeff (j : Fin 79) (i : Fin 3) : ℤ :=
  let code := localReplay456_supportWords[j.val/16]! >>> (86*(j.val%16))
  (((code >>> (2+28*i.val)) % (2^28)):ℤ)-100000000

private def localReplay456_directUpper (j : Fin 79) (i : Fin 3) : ℕ :=
  (localReplay456_directCaps[j.val]! >>> (27*i.val)) % (2^27)

private abbrev localReplay456_directValid (j : Fin 79) : Prop :=
  (∀ i : Fin 3, (localReplay456_directCoeff j i).natAbs≤100000000 ∧
    (localReplay456_directCoeff j i).natAbs^31≤(100000000:ℕ)^10*(localReplay456_directUpper j i)^21) ∧
  localReplay456_directUpper j 0 + localReplay456_directUpper j 1 + localReplay456_directUpper j 2≤100000000

private def localReplay456_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤79) (j : Fin n) :
    Fin 79 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay456_supportThrough32 : ∀ j : Fin 32,localReplay456_directValid (localReplay456_supportIndex 0 (by decide) j) := by
  decide +kernel

private theorem localReplay456_supportThrough64 : ∀ j : Fin 32,localReplay456_directValid (localReplay456_supportIndex 32 (by decide) j) := by
  decide +kernel

private theorem localReplay456_supportThrough79 : ∀ j : Fin 15,localReplay456_directValid (localReplay456_supportIndex 64 (by decide) j) := by
  decide +kernel

private theorem localReplay456_support_checked : ∀ j,localReplay456_directValid j := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay456_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay456_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h64 : j.val<64
  · let offset : Fin 32 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay456_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay456_supportThrough64 offset
    rwa [atIndex] at valid
  by_cases h79 : j.val<79
  · let offset : Fin 15 := ⟨j.val-64,by omega⟩
    have atIndex : localReplay456_supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := localReplay456_supportThrough79 offset
    rwa [atIndex] at valid
  omega

private def localReplay456_packedTree0 : ScopedClippedTree 79 13 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2462937715545955223903216839229945875836878258305364816122680413054637907686332066061481896855214340782821451302695812872777923842934578046852702679367883291652222329767333616112594744560944020545056231085926109931075460163548578220712298961305856 (-355803154385543317743/100000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2345243327718987349064286067182089081960708647012935034248562277964073115602261697653323600985616753212374538841875675017153108092491364927409451468256125774094955467809566021158632461823213022493550050226959466945388572231867464452365000545009920 (-19569689988535807159597/5500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2512320822060412013834774203161682212418131874741085119170605557322408045219287274589007888299509208285468413049739797229247957459960208986640625624909397481742361981520351850737209805867845600643276695242908470695857462304786164977079441668477058 (-678459724330687963571138979/190662625000000000000000000:ℚ) true)))

private theorem localReplay456_packedTree0OK : localReplay456_packedTree0.check localReplay456_model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 false false).bisect 0 false false).bisect 2 false false)=true := by
  decide +kernel

private def localReplay456_packedTree1 : ScopedClippedTree 79 13 :=
  .split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1010913940133008910885368134686780676060266446773040761016608400900682866992628583782008626375969697185110479339634006390169620764662133207169082758095400295249876357412635912590184558092039670264077700954166504101588891942327775368380935926874242 (-338305256998371505320603327/95331312500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1149994786094595218210318403825877850462351420464885184906023291317794820285838486318231168753838900234262789668367977698451974538439652587940053566056522331640364692111240572684557118461795302119839009201111513716097189093304360762215783518306566 (-28492570295046679229098493/8027900000000000000000000:ℚ) true))

private theorem localReplay456_packedTree1OK : localReplay456_packedTree1.check localReplay456_model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 false false)=true := by
  decide +kernel

private def localReplay456_packedTree2 : ScopedClippedTree 79 13 :=
  .split 1 false
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1255314954043883174097018017644317118864119849617546910733752429236195613902909755869020039040536696569766092283879210363357473405094525720211886450530103912362622436236515797033062016871696382207717400131602292309504870071574799625634475787649154 (-29756757667709955254444612049/8389155500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1270232083738176854629310562286621757394807440842662531173643649041650133939216685942148009560930166952632053717306055802931624149683529259144816646283843360253344957239479901206886454927874133781644900514800743765057160386648380891298245819367686 (-444389639004152308609/125000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1347266768885570925724060946939610082578991438482573353335165081665882479080011803723103924551821032933376119924184821264987671800832901380039737558691482275240800939730751718800041236738972925199669242777475127877846362590019420372373766993158273 (-886315578145541263521/250000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1384976891008919081337120972400657710734740202535106871558351044276961237861024088870094971185848643661161193330057259496273367754789457538098259104438961268210504330670407487408891566497737906642589180727691610562242236629387269815811320654258306 (-1356974513497919184903607209/381325250000000000000000000:ℚ) true)))

private theorem localReplay456_packedTree2OK : localReplay456_packedTree2.check localReplay456_model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 false true)=true := by
  decide +kernel

private def localReplay456_packedTree3 : ScopedClippedTree 79 13 :=
  .split 1 false localReplay456_packedTree1 localReplay456_packedTree2

private theorem localReplay456_packedTree3OK : localReplay456_packedTree3.check localReplay456_model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 false false).bisect 0 false false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay456_packedTree1OK,localReplay456_packedTree2OK⟩

private def localReplay456_packedTree4 : ScopedClippedTree 79 13 :=
  .split 2 false localReplay456_packedTree0 localReplay456_packedTree3

private theorem localReplay456_packedTree4OK : localReplay456_packedTree4.check localReplay456_model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay456_packedTree0OK,localReplay456_packedTree3OK⟩

private def localReplay456_packedTree5 : ScopedClippedTree 79 13 :=
  .split 0 false
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2653551217080935675740308660940863467414070971487424085133548204333364111690233014704421383466269047912052867191949809431308377687706737968499893248394085672659340414910852679202696430335437374051852510565550198948884665625773053177479961306288393 (-16942667877172451852421581/4766565625000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1418568211873394443281183180265948351088216969321219722077007744836731515958393973339767019325076983721396491368816533548743454018544959592805778470291950261104271630738440440195647468699203299179352460790292317155178106878163516004191352318431498 (-177923694403271961539/50000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2654955224823027471593425654563158367722864638910970391258629402305125096472601097787052274926139837060998843632291556140247320838776937155198502892069752174573246553325148349311186764169997515504591779089198217487523148409269098288738676483035403 (-17778724274612360443/5000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1810459271447520804934909620324103032370569448978213640293891840438219265788911855776601695219994526321184419770043139645473469510836256806315210484671044620446508474837928673765597118315723665943450155447336427962042138633528411492428836416028939 (-135525299297628314591774889/38132525000000000000000000:ℚ) true)))

private theorem localReplay456_packedTree5OK : localReplay456_packedTree5.check localReplay456_model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 false false).bisect 0 false true)=true := by
  decide +kernel

private def localReplay456_packedTree6 : ScopedClippedTree 79 13 :=
  .split 0 false localReplay456_packedTree4 localReplay456_packedTree5

private theorem localReplay456_packedTree6OK : localReplay456_packedTree6.check localReplay456_model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay456_packedTree4OK,localReplay456_packedTree5OK⟩

private theorem localReplay456_tree_checked : localReplay456_tree.check localReplay456_model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 false false)=true := by
  rw [show localReplay456_tree=localReplay456_packedTree6 from rfl]
  exact localReplay456_packedTree6OK

private theorem localReplay456_scoped_sound_of_rows {n ns nc : ℕ} {M : ClippedChartReplay n ns nc 0}
    {p : ℝ} {a : ℚ} {X : Matrix3} (base : ClippedRowsHold M p a X) {R : RatioRanges}
    (hR : R.Contains X M.core.orders M.core.signs) (localReplay456_tree : ScopedClippedTree ns nc)
    (banks : localReplay456_tree.BanksSound M p X R) (checking : localReplay456_tree.check M R=true) : False := by
  induction localReplay456_tree generalizing R with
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

private theorem localReplay456_numeric300Collision51ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTfbeGrouped4Support16 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay456_model.core.parameters p X localReplay456_model.core.orders localReplay456_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay456_model.core.signs i (localReplay456_model.core.orders i 0))
    (bank : localReplay456_tree.BanksSound localReplay456_model p X ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 false false))
    (ranges : ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 false false).Contains X localReplay456_model.core.orders localReplay456_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(3 : ℝ) by norm_num).trans_le hL
  have hCore : ClippedRowsHold localReplay456_model p (3:ℚ) X := by
    refine ⟨chart,by norm_num,(by simpa using hL),localReplay456_cap_checked,mainPos,fun j => Fin.elim0 j,?_,?_⟩
    · simp only [localReplay456_model,asRow,Row.eval]
      simp
    · intro j
      apply lpSupportRow_of_norm_support
      intro x
      have h := localReplay456_support_checked j
      have power (i : Fin 3) :
          (localReplay456_directCoeff j i).natAbs^31 * (100000000:ℕ)^21 ≤
            (localReplay456_directUpper j i)^21 * (100000000:ℕ)^31 := by
        have H := Nat.mul_le_mul_right ((100000000:ℕ)^21) (h.1 i).2
        convert H using 1
        rw [show (31:ℕ)=10+21 from rfl,pow_add]
        ac_rfl
      have bound := integer_support_interval (b := (31/10:ℝ)) (m := 31) (n := 21) (D := 100000000)
        (by norm_num) (by norm_num) pPositive (by norm_num) hU (by norm_num)
        (localReplay456_directCoeff j) (localReplay456_directUpper j) (fun i => (h.1 i).1) power h.2 x
      change (∑ i : Fin 3, (((localReplay456_directCoeff j i : ℚ)/100000000 : ℚ) : ℝ)*x i) ≤ lpNorm p x
      norm_num only [Nat.cast_ofNat] at bound
      simpa only [Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat] using bound
  exact localReplay456_scoped_sound_of_rows hCore ranges localReplay456_tree bank localReplay456_tree_checked

theorem exclude300Collision51ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTfbeGrouped4Support16 {p : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
    (ordered : OrderedChart p (localReplay456_model.core.parameters.k:ℝ) (localReplay456_model.core.parameters.A:ℝ)
      (localReplay456_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay456_model.core.orders localReplay456_model.core.signs)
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
    (region : ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 false false).Contains (pairOrbitRow P) localReplay456_model.core.orders localReplay456_model.core.signs) : False := by
  have hA : (localReplay456_model.core.parameters.A:ℝ)<3 := by
    change (((2525301/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<localReplay456_model.core.parameters.k := by
    change (1:ℝ)<(((27331/25000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<localReplay456_model.core.parameters.d := by
    change (0:ℝ)<(((693361/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay456_model.core.parameters.firstTail:ℝ)=(251984209979/200000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)=(251984209979/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay456_model.core.parameters.firstTail:ℝ)+(localReplay456_model.core.parameters.secondTail:ℝ)=(576899828123/400000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)+(((14586281633/80000000000:ℚ):ℚ):ℝ)=(576899828123/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (3 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(251984209979/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(3:ℚ)) ⟨251984209979, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(576899828123/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(3:ℚ)) ⟨576899828123, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay456_model.core.signs i (localReplay456_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply localReplay456_numeric300Collision51ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTfbeGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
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

private def localReplay457_supportWords : Array ℕ := #[609895937580055227975596698616681875695783945076048127099536653492529990555827053816786891846371904371972158524197738092687323374321690592103013738104058235477544112769575972095165598943529829636400107818604882845615337092733774452387471834727356063294343290605086552476836965670988249861865249625721481644271596897354247995634992956217050147832541886705337328559598744155669243016517343511940356285359042980197341,
  619715353156722462072165906335543002650522177201148938753869034483010030212988286174156891532583848330102389856521097393987466708412553326429586833521843612469003028524249738193170155130737265471831164385540116260928568725065740572892523036595874190722171200881521914834983858972487702541645019517645172560414573738710910730446104055901821185840751393212899945144875425936571378459733224220483812807109581064420628,
  688885569194535197093593125676414386164730767299449686660006496791279986599651395390181005718564755490903879268278155042321738637265312521513163567475421939382590625377257055190583233814505549353474862331212764945749183651053024582242473750402928253343578274720359513964489014200822859901924435412913017368593467410596020835700215856092815504429530142006396565835052332387318636838736453475654170069837331075269151,
  2833758245009039816625150175936423281449699665166326264162767652803465317479453388486887124652030298425867046422574727859310937315996036799756345560552550836629346697297521386685941011911593737966311322218014559992583358564134768172160887049422231956435936040]

private def localReplay457_model : ClippedChartReplay 64 58 14 0 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![0,1,2],![1,2,0]],![![true,true,true],![true,true,false],![false,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (31/21:ℚ) localReplay457_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8711550119403/10000000000000:ℚ),(844434497929/2500000000000:ℚ),(1017316715621/7500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(13/16:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3857906444151/5000000000000:ℚ),(147043363537/312500000000:ℚ),(40038613721/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(13/16:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3385898834423/5000000000000:ℚ),(139295950343/312500000000:ℚ),(36256551147/125000000000:ℚ)⟩⟩,⟨⟨(13/16:ℚ),(7/8:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3656420222851/5000000000000:ℚ),(162542303637/312500000000:ℚ),(15240704169/250000000000:ℚ)⟩⟩,⟨⟨(13/16:ℚ),(7/8:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(18980905887661/30000000000000:ℚ),(309199466473/625000000000:ℚ),(561447273853/1875000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5781194206019/10000000000000:ℚ),(5463659407171/7500000000000:ℚ),(1017316715621/7500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(718178295591/1000000000000:ℚ),(1058091317/1953125000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(7/8:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3764912803551/5000000000000:ℚ),(154792833587/312500000000:ℚ),(282364698057/1750000000000:ℚ)⟩⟩,⟨⟨(7/8:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3358863043827/5000000000000:ℚ),(183796387853/312500000000:ℚ),(288928942579/5000000000000:ℚ)⟩⟩,⟨⟨(7/8:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(5662687698109/10000000000000:ℚ),(28138162527/50000000000:ℚ),(1566087749783/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(7/8:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(6180101674739/10000000000000:ℚ),(5064751938451/7500000000000:ℚ),(1017316715621/7500000000000:ℚ)⟩⟩,⟨⟨(7/8:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5249317581059/10000000000000:ℚ),(6614707366479/8750000000000:ℚ),(282364698057/1750000000000:ℚ)⟩⟩,⟨⟨(7/8:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3358863043827/5000000000000:ℚ),(183796387853/312500000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5363769531251/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(5363769531251/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(5363769531251/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(5363769531251/10000000000000:ℚ),(5363769531251/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(5363769531251/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(5363769531251/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(5363769531251/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(5363769531251/10000000000000:ℚ),(5363769531251/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(6699218750001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(6699218750001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(6699218750001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(6699218750001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(6699218750001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(6699218750001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(6699218750001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def localReplay457_tree : ScopedClippedTree 58 14 :=
  .split 1 false
  (.split 0 false
  (.split 1 false
  (.split 1 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2779310438129813979553048548545611295233792486850052282708585021278415781020845048339259913254721069528590358463912658766270539673536045584795293598652040995244283510389897972965741924682896185672413171280056768206161609695866071974981866336682240 (-1355498049372000587552324467/381325250000000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2904900718781772753215700751690243098841220709538713389578203096921788391344521042380702751957779210947935734172659631358823337956061400239394475563076309870882232533101790495736847501385096071267708861796104392483891230374400914797978112927481984 (-13069411367263301317/3906250000000000000:ℚ) true)))
  (.split 1 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2790192611637343034346618471128450760082326357427289808741597801365645817834288903797884042655969123548275133704000529569971421169449279140127728485900019729704287357555769416076772218566118178833039054575411278797532536495176064312099288814321920 (-135484191915119528331637561/38132525000000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2917266968298450227886667073306267507552284671382508741392881270998134103782597416604379015306881633290357102938876979693145331092330688593642412250229914513756180031365258127662476633817567213979200296989527103989492396096237151071014999546015872 (-840003095644649167/250000000000000000:ℚ) true))))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2365353616450719794400012720146226722027957739265250672602749355185126015833599482913970851300306805056436894336890672215716307515431746694747814995244957848094977715163826658003878755922092138761723915031095634919690492266942909632998416215687430 (-3112085252283095570079/875000000000000000000:ℚ) true)))
  (.split 0 false
  (.split 1 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2848217985795439642822309600894050581504234937251087043486865242966439238076063888813115411812081583231676692871591395185044480630481176687114630155983302657825831321758358386659851863847263537777259143215929009439287802085009832543001558599467264 (-888103623049388842631/250000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2940871999860158864934631043827933582053127437333034769884777194211526169687422797296053856902289209020989239911040993788993896549883255433705797707763358100336135040496606063197866390253001131871601566784924398222973523267173396683848218540216450 (-2583249732421041336153855783/762650500000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2198171413445153486512338474904597565358558750048055033040882034989740292079273080042704229720546602950552835021550067619809296079882640083124266607015751374867125613885823005333885021728592870362979509735973428546516643328034168601852555607613707 (-18955731755075063034648331031/5338553500000000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2206413678363614566508524563200248792748267330467815517429477451313459748610315265616195491596683926856402961953336117087795655714659861069123499739372864921188575245514573925147884518271635586675304254622577043763850039521208902053419441452101900 (-442706737516671396849/125000000000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2907660156738935740097147274521775678193029220441333651984048566521883957295950816280480961408386563987172094353533615722472874412703754674948860211173925593144807430569703907841362390128544637758342664548338610017384156867550879047556131390603394 (-837236897984885787/250000000000000000:ℚ) true))))

private theorem localReplay457_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay457_model.capPower j) (localReplay457_model.caps j) (3:ℚ) := by
  decide +kernel

private def localReplay457_directCaps : Array ℕ := #[33886826147883924848662, 29671530999331640043, 775687240695389602841, 192628191326344879721001, 202783880464151354227196, 33890158745481520841704, 53011253709192372100796, 898423132386711174374407, 828320299101404475608419, 543747244418564371219589, 128227217880329149444, 108113514993168689906392, 1023475347835554708213, 175212015041729939933879, 31643979133956934756391, 1261157651932383510125, 185673624780664608324542, 57710201264278183803779, 209906737537270479127005, 1734450201344695719236, 101855310130188234166, 10898195350966351844067, 89428061826072874421505, 1857146251689206465465, 68841153936388693126870, 45366747329992051825, 39035106990413163197212, 398311710096267300841840, 26704352269204749890, 333933114156821907243392, 38519768574935147885253, 1634142988587156618419, 1578518228999384780032, 55450444436934502215, 1562521740238331119942, 120387427448480112040241, 209789842166539425818147, 17636576560613841274705, 114042251303348977267478, 313279894743626396293969, 313279894743626396293969, 78669835535326444648, 406103368853862317084190, 97682322049249072, 641081386006166492837, 102446527864188346477060, 313508731447951821890745, 80002316789632727770582, 268106809094103033265640, 79406020883429762028368, 117606257446978471438, 3603531768369921356662, 346074656369762530916357, 19202341530597810775625, 151934782145719827111306, 106773864199665144043, 422715509170274404294554, 2166851888536567219779]

private def localReplay457_directCoeff (j : Fin 58) (i : Fin 3) : ℤ :=
  let code := localReplay457_supportWords[j.val/16]! >>> (86*(j.val%16))
  (((code >>> (2+28*i.val)) % (2^28)):ℤ)-100000000

private def localReplay457_directUpper (j : Fin 58) (i : Fin 3) : ℕ :=
  (localReplay457_directCaps[j.val]! >>> (27*i.val)) % (2^27)

private abbrev localReplay457_directValid (j : Fin 58) : Prop :=
  (∀ i : Fin 3, (localReplay457_directCoeff j i).natAbs≤100000000 ∧
    (localReplay457_directCoeff j i).natAbs^31≤(100000000:ℕ)^10*(localReplay457_directUpper j i)^21) ∧
  localReplay457_directUpper j 0 + localReplay457_directUpper j 1 + localReplay457_directUpper j 2≤100000000

private def localReplay457_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤58) (j : Fin n) :
    Fin 58 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay457_supportThrough32 : ∀ j : Fin 32,localReplay457_directValid (localReplay457_supportIndex 0 (by decide) j) := by
  decide +kernel

private theorem localReplay457_supportThrough58 : ∀ j : Fin 26,localReplay457_directValid (localReplay457_supportIndex 32 (by decide) j) := by
  decide +kernel

private theorem localReplay457_support_checked : ∀ j,localReplay457_directValid j := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay457_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay457_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h58 : j.val<58
  · let offset : Fin 26 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay457_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay457_supportThrough58 offset
    rwa [atIndex] at valid
  omega

private def localReplay457_packedTree0 : ScopedClippedTree 58 14 :=
  .split 1 false
  (.split 1 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2779310438129813979553048548545611295233792486850052282708585021278415781020845048339259913254721069528590358463912658766270539673536045584795293598652040995244283510389897972965741924682896185672413171280056768206161609695866071974981866336682240 (-1355498049372000587552324467/381325250000000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2904900718781772753215700751690243098841220709538713389578203096921788391344521042380702751957779210947935734172659631358823337956061400239394475563076309870882232533101790495736847501385096071267708861796104392483891230374400914797978112927481984 (-13069411367263301317/3906250000000000000:ℚ) true)))
  (.split 1 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2790192611637343034346618471128450760082326357427289808741597801365645817834288903797884042655969123548275133704000529569971421169449279140127728485900019729704287357555769416076772218566118178833039054575411278797532536495176064312099288814321920 (-135484191915119528331637561/38132525000000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2917266968298450227886667073306267507552284671382508741392881270998134103782597416604379015306881633290357102938876979693145331092330688593642412250229914513756180031365258127662476633817567213979200296989527103989492396096237151071014999546015872 (-840003095644649167/250000000000000000:ℚ) true)))

private theorem localReplay457_packedTree0OK : localReplay457_packedTree0.check localReplay457_model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def localReplay457_packedTree1 : ScopedClippedTree 58 14 :=
  .leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2365353616450719794400012720146226722027957739265250672602749355185126015833599482913970851300306805056436894336890672215716307515431746694747814995244957848094977715163826658003878755922092138761723915031095634919690492266942909632998416215687430 (-3112085252283095570079/875000000000000000000:ℚ) true)

private theorem localReplay457_packedTree1OK : localReplay457_packedTree1.check localReplay457_model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 1 false false).bisect 0 false true)=true := by
  decide +kernel

private def localReplay457_packedTree2 : ScopedClippedTree 58 14 :=
  .split 0 false localReplay457_packedTree0 localReplay457_packedTree1

private theorem localReplay457_packedTree2OK : localReplay457_packedTree2.check localReplay457_model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay457_packedTree0OK,localReplay457_packedTree1OK⟩

private def localReplay457_packedTree3 : ScopedClippedTree 58 14 :=
  .split 1 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2848217985795439642822309600894050581504234937251087043486865242966439238076063888813115411812081583231676692871591395185044480630481176687114630155983302657825831321758358386659851863847263537777259143215929009439287802085009832543001558599467264 (-888103623049388842631/250000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2940871999860158864934631043827933582053127437333034769884777194211526169687422797296053856902289209020989239911040993788993896549883255433705797707763358100336135040496606063197866390253001131871601566784924398222973523267173396683848218540216450 (-2583249732421041336153855783/762650500000000000000000000:ℚ) true))

private theorem localReplay457_packedTree3OK : localReplay457_packedTree3.check localReplay457_model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 1 false true).bisect 0 false false)=true := by
  decide +kernel

private def localReplay457_packedTree4 : ScopedClippedTree 58 14 :=
  .split 1 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2198171413445153486512338474904597565358558750048055033040882034989740292079273080042704229720546602950552835021550067619809296079882640083124266607015751374867125613885823005333885021728592870362979509735973428546516643328034168601852555607613707 (-18955731755075063034648331031/5338553500000000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2206413678363614566508524563200248792748267330467815517429477451313459748610315265616195491596683926856402961953336117087795655714659861069123499739372864921188575245514573925147884518271635586675304254622577043763850039521208902053419441452101900 (-442706737516671396849/125000000000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2907660156738935740097147274521775678193029220441333651984048566521883957295950816280480961408386563987172094353533615722472874412703754674948860211173925593144807430569703907841362390128544637758342664548338610017384156867550879047556131390603394 (-837236897984885787/250000000000000000:ℚ) true))

private theorem localReplay457_packedTree4OK : localReplay457_packedTree4.check localReplay457_model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 1 false true).bisect 0 false true)=true := by
  decide +kernel

private def localReplay457_packedTree5 : ScopedClippedTree 58 14 :=
  .split 0 false localReplay457_packedTree3 localReplay457_packedTree4

private theorem localReplay457_packedTree5OK : localReplay457_packedTree5.check localReplay457_model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay457_packedTree3OK,localReplay457_packedTree4OK⟩

private def localReplay457_packedTree6 : ScopedClippedTree 58 14 :=
  .split 1 false localReplay457_packedTree2 localReplay457_packedTree5

private theorem localReplay457_packedTree6OK : localReplay457_packedTree6.check localReplay457_model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay457_packedTree2OK,localReplay457_packedTree5OK⟩

private theorem localReplay457_tree_checked : localReplay457_tree.check localReplay457_model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 false true).bisect 2 false false)=true := by
  rw [show localReplay457_tree=localReplay457_packedTree6 from rfl]
  exact localReplay457_packedTree6OK

private theorem localReplay457_scoped_sound_of_rows {n ns nc : ℕ} {M : ClippedChartReplay n ns nc 0}
    {p : ℝ} {a : ℚ} {X : Matrix3} (base : ClippedRowsHold M p a X) {R : RatioRanges}
    (hR : R.Contains X M.core.orders M.core.signs) (localReplay457_tree : ScopedClippedTree ns nc)
    (banks : localReplay457_tree.BanksSound M p X R) (checking : localReplay457_tree.check M R=true) : False := by
  induction localReplay457_tree generalizing R with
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

private theorem localReplay457_numeric300Collision51ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTfbfiGrouped4Support16 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay457_model.core.parameters p X localReplay457_model.core.orders localReplay457_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay457_model.core.signs i (localReplay457_model.core.orders i 0))
    (bank : localReplay457_tree.BanksSound localReplay457_model p X (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 false true).bisect 2 false false))
    (ranges : (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 false true).bisect 2 false false).Contains X localReplay457_model.core.orders localReplay457_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(3 : ℝ) by norm_num).trans_le hL
  have hCore : ClippedRowsHold localReplay457_model p (3:ℚ) X := by
    refine ⟨chart,by norm_num,(by simpa using hL),localReplay457_cap_checked,mainPos,fun j => Fin.elim0 j,?_,?_⟩
    · simp only [localReplay457_model,asRow,Row.eval]
      simp
    · intro j
      apply lpSupportRow_of_norm_support
      intro x
      have h := localReplay457_support_checked j
      have power (i : Fin 3) :
          (localReplay457_directCoeff j i).natAbs^31 * (100000000:ℕ)^21 ≤
            (localReplay457_directUpper j i)^21 * (100000000:ℕ)^31 := by
        have H := Nat.mul_le_mul_right ((100000000:ℕ)^21) (h.1 i).2
        convert H using 1
        rw [show (31:ℕ)=10+21 from rfl,pow_add]
        ac_rfl
      have bound := integer_support_interval (b := (31/10:ℝ)) (m := 31) (n := 21) (D := 100000000)
        (by norm_num) (by norm_num) pPositive (by norm_num) hU (by norm_num)
        (localReplay457_directCoeff j) (localReplay457_directUpper j) (fun i => (h.1 i).1) power h.2 x
      change (∑ i : Fin 3, (((localReplay457_directCoeff j i : ℚ)/100000000 : ℚ) : ℝ)*x i) ≤ lpNorm p x
      norm_num only [Nat.cast_ofNat] at bound
      simpa only [Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat] using bound
  exact localReplay457_scoped_sound_of_rows hCore ranges localReplay457_tree bank localReplay457_tree_checked

theorem exclude300Collision51ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTfbfiGrouped4Support16 {p : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
    (ordered : OrderedChart p (localReplay457_model.core.parameters.k:ℝ) (localReplay457_model.core.parameters.A:ℝ)
      (localReplay457_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay457_model.core.orders localReplay457_model.core.signs)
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
    (region : (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 false true).bisect 2 false false).Contains (pairOrbitRow P) localReplay457_model.core.orders localReplay457_model.core.signs) : False := by
  have hA : (localReplay457_model.core.parameters.A:ℝ)<3 := by
    change (((2525301/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<localReplay457_model.core.parameters.k := by
    change (1:ℝ)<(((27331/25000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<localReplay457_model.core.parameters.d := by
    change (0:ℝ)<(((693361/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay457_model.core.parameters.firstTail:ℝ)=(251984209979/200000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)=(251984209979/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay457_model.core.parameters.firstTail:ℝ)+(localReplay457_model.core.parameters.secondTail:ℝ)=(576899828123/400000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)+(((14586281633/80000000000:ℚ):ℚ):ℝ)=(576899828123/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (3 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(251984209979/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(3:ℚ)) ⟨251984209979, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(576899828123/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(3:ℚ)) ⟨576899828123, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay457_model.core.signs i (localReplay457_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply localReplay457_numeric300Collision51ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTfbfiGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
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

private def localReplay458_supportWords : Array ℕ := #[631769192751864278996614147122493771199977892777305349573813489565853183989895945146528035297815847873821609892664959603977959542746002535123964387282726483183903517275322707389339800905310739592605141568726697836816472577027884284652674328024342216894571013229716985322851922596138995544285675439876184780015074686842211587530064674056847781466900323292702545624341820999780533728372637596196052184185584904348664,
  479675850165879174451993735258280425180075684940559618596840891001565647218209102376583110479620917966429506877413052322189213240663135894903052654913963217102203540605924415118795013411174154891603081240898001862297137958909288932223601463870173377252072987401951769862736554983766396045669199502738602204786446031908234819399327095497484444984773669084294905832051013329527477189882638801486936372405271426356671,
  160349379475494912287476078648209745428746316036026134013032423802252770047476982191649585788294700477661183765182635291397585063707612817186498989698428490148210085995588888698619552489686983813725643850833380899207603802094806690746263045919307086175325955829148211095985704044688094996672409954644749464758995904959669609763134126673158001293519208407965467624142373185235246507591690613148661329238406492014848,
  395813112712434966901561296078112747793115599138767875226476026117431568607936234454680620704379591922964668395918973058640963278158548723473626683923898523460463600566982713233774762607841693507536277006824323655978213606956005349310176532439634372970832678829860861634257190932092821309813833932714376843063326618637324399535108581900296119935699467134313677260996317395512186809935394931715042944833706393016845,
  615683013912503195229379635423950610419505081245879135410116739709460563277347476374018891580074525991579054726043904825138401791775588314492014831782275923581755665163663855292703280306121484029387852817919374188328905442219900394708030273650558458892093672505654891176772230520819431829191580606937922313130336210813247357037564343098216678781396508384525502116852961880461751912585106528856419918506979216364410,
  486335684573821362647021183341260077675896993796328376569875034650142953102453830410009039325163054437855872095999823819858567452111256643725120915413969765179557723250488840870537329113702333478169931696981092067952647156860137430835302941353355037538878484194912323621750889784265441483362834676771079525338791736148628184745460404451569216278153096433849203538471761793886353329006052303672386898507092322607761,
  2788841102748023237573650101964478612833699166773335796720209674863729633240484788002869266751941570808216505952259767935462409216352261686603375119812542949469198814422710823043079213231562199213596531969176460866200236957795595517344602086113038444411216143]

private def localReplay458_model : ClippedChartReplay 64 106 18 0 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![0,1,2],![1,2,0]],![![true,true,true],![true,true,false],![false,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (31/21:ℚ) localReplay458_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8711550119403/10000000000000:ℚ),(844434497929/2500000000000:ℚ),(1017316715621/7500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(13/16:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3857906444151/5000000000000:ℚ),(147043363537/312500000000:ℚ),(40038613721/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2050406932893/2500000000000:ℚ),(2198791383689/5000000000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(13/16:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3385898834423/5000000000000:ℚ),(139295950343/312500000000:ℚ),(36256551147/125000000000:ℚ)⟩⟩,⟨⟨(13/16:ℚ),(7/8:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3656420222851/5000000000000:ℚ),(162542303637/312500000000:ℚ),(15240704169/250000000000:ℚ)⟩⟩,⟨⟨(13/16:ℚ),(7/8:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(18980905887661/30000000000000:ℚ),(309199466473/625000000000:ℚ),(561447273853/1875000000000:ℚ)⟩⟩,⟨⟨(7/8:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3358863043827/5000000000000:ℚ),(183796387853/312500000000:ℚ),(288928942579/5000000000000:ℚ)⟩⟩,⟨⟨(7/8:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(5662687698109/10000000000000:ℚ),(28138162527/50000000000:ℚ),(1566087749783/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(13/16:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3857906444151/5000000000000:ℚ),(147043363537/312500000000:ℚ),(242245572411/1625000000000:ℚ)⟩⟩,⟨⟨(13/16:ℚ),(7/8:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3656420222851/5000000000000:ℚ),(162542303637/312500000000:ℚ),(282364698057/1750000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(13/16:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1281239169343/2000000000000:ℚ),(193546310659/300000000000:ℚ),(1017316715621/7500000000000:ℚ)⟩⟩,⟨⟨(13/16:ℚ),(7/8:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(5916325140767/10000000000000:ℚ),(344397479769/625000000000:ℚ),(36256551147/125000000000:ℚ)⟩⟩,⟨⟨(7/8:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5249317581059/10000000000000:ℚ),(6614707366479/8750000000000:ℚ),(282364698057/1750000000000:ℚ)⟩⟩,⟨⟨(7/8:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3358863043827/5000000000000:ℚ),(183796387853/312500000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(7/8:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3764912803551/5000000000000:ℚ),(154792833587/312500000000:ℚ),(282364698057/1750000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2050406932893/2500000000000:ℚ),(2198791383689/5000000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7121851197247/10000000000000:ℚ),(2084234503131/5000000000000:ℚ),(1566087749783/5000000000000:ℚ)⟩⟩,⟨⟨(7/8:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(5249317581059/10000000000000:ℚ),(46340944961/75000000000:ℚ),(561447273853/1875000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5363769531251/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(5363769531251/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(5363769531251/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(5363769531251/10000000000000:ℚ),(5363769531251/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(5363769531251/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(5363769531251/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(5363769531251/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(5363769531251/10000000000000:ℚ),(5363769531251/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(6699218750001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(6699218750001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(6699218750001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5363769531251/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(5363769531251/10000000000000:ℚ),(5363769531251/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(5363769531251/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5363769531251/10000000000000:ℚ),(5363769531251/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(6699218750001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5363769531251/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(5363769531251/10000000000000:ℚ),(5363769531251/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(5363769531251/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(5363769531251/10000000000000:ℚ),(5363769531251/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(6699218750001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(6699218750001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(6699218750001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(6699218750001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(6699218750001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(6699218750001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def localReplay458_tree : ScopedClippedTree 106 18 :=
  .split 0 false
  (.split 1 false
  (.split 1 false
  (.split 1 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1131545353895277615347114437676608571643931121511459947432933684790726023352407487335050379488019479388559263962841726002729913895469226966959700015542820427606015344122343631473587351339275965520673318617313209954365675382071756579552570322583808 (-678414593214745375240588759/190662625000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2937954274701008720500625389758097423239624226025210595932170587392680877957236598259995834787667810943244082355818406905123703616517358349352350946990769759572357212233004543977783841799105295361382392281490087603535405585321420321066523135799426 (-12903433971414762182484689/3813252500000000000000000:ℚ) true)))
  (.split 1 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1240522641244755441149903966254176839153114049457935872939989137617668118694762941286487020668665305398271730633294163688266321827836969591982964030714958974529784280847198580910840519264886415481544741579258685982204960747315093439535312523886848 (-1356337197733446909178021089/381325250000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2943483413106297881253230990700007443347277493156346985698885360691817260209957400465548236525314886890543073026779576724949952493210557766231597623042346492365473171739634919708950747175678725027754261424508328548593968034565888898307382931710082 (-105943987476073217883/31250000000000000000:ℚ) true))))
  (.split 1 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1688790851206282701694081672132224186076724080521404939818750400570730099313331332294994806676525855824143708223121816766936892347126438787043108167480606718615904506387551690497282096611478501385190085667871536506156858346105813544175677222027520 (-1779378198765441033693/500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2945247024783000988901144604535467913097701270174657798490634450659219186874840386904868865962214859556207195947886895181870327474576160218769506019541970282204147997356309278766902099628484093927172333682072597387538919092266443602599252945629314 (-1303586799438220606783249919/381325250000000000000000000:ℚ) true))))
  (.split 1 false
  (.split 0 false
  (.split 1 false
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1548091579163497365786018669721266039587934894531169925733542379763193025032335483403166880200585144756414144513551370282894852710942725924208018769053769810468278172902100194217864335891674297977848435969968430627136905856579704157756978822512904 (-722990052542694952083/203125000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1640503851658092426925916100838199225601002767906355674111480780325646924277835070517858634640995419990973480977018292227563508280906713859675862204511771252748221750079329983315290070549545397793536687873984714412602928050242444012940154691780873 (-35288568026158355132879256009/9914456500000000000000000000:ℚ) true)))
  (.split 0 false
  (.split 1 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1157894924569400667762879379858807779439497879526014999334987647081290351787434847983339834299628992952710420530379584486223690700920577376912924947094031061077140511980308246329672860384111652509205429572628996486302137586246903077049462596665610 (-169654799445462792200221329/47665656250000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2902216790878675393733449035224712073298248265223764836264800031668445143383871692206089998777803301741242513231586600189759684741087259667372545636199360650292227640652886486725482379595922035203263725638497283393041383420750806582268039319179392 (-5431851982127675057/1625000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 538614779187873085170680238139475448096428509464348666743128756681914363624046904435623227643479390406558109088690160968412844326290960985066728228443535077072945321875412749763300811141434297641876502236219811065554486686710126474204789864530050 (-134913132609773258200740903/38132525000000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2949851601312080938861597392977744346287635326464437898463875160500117682391156432026299980221480784263588497954753243071400305306570075215753628531812047594054507021544477732051376207001772180422430377645173854192715753025548785107141445445443712 (-424692786570834063/125000000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2899353321477587456441331658623242421654538409317114330390272917045453343528464323881917458859171204505503817320207980551032606794639239427291391016418687802201428994522153616677334133982478913977705762613694613285103801469896463721709491702321280 (-584391495263999037197/175000000000000000000:ℚ) true)))))
  (.split 2 true
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2482244430397731412433798332066238417835120223237306681987742838023342661028377074689573207251821437006407099944106741149441826237017569772069973746738554710068074326999956802097631612987711383327323044786590639421195667596587916015124764329767180 (-311095632387707722911/87500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1672556684473769614737927034204528007847301124500566368426146822574293196190554583647875702921554641952895631782480964334057160521870506439180168892286879978119729579300469255191474622757201953406645380427056210703420209354105399206705573431800076 (-1353521832727692654533730687/381325250000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 1 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1263055789486378739245933763905653095518545757063425222981917303983104417531413913757897005347442972234433602786417817392631955725659258814723179468776666933097378813489807653911496758468153306092372887613942312066989952326791271860956844060967176 (-17643472164561195227091363957/4957228250000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 615574761736074402147789409678227161787166398344578245353757677920488773907480123169371470798906053075308747433008147169966167052989363276334797224995158132348676974254753607218970260593771860742343889056903412644579315978699006747550199772479748 (-168738553552979520148362477/47665656250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3001628577101804412133011553931400406205120479695586752881299947430483471109319752097445486553696425529948824445463504557330315982414489422826366712348278970187971575096514509921954296392390532030918477650742344588958967177036540915687346405056640 (-1318309031434789883649069411/381325250000000000000000000:ℚ) true))))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2945523200396406518250578146056757993095669255088289501461635308404427549997117035951522065422895869690013745769305904283787989157997818124972038962359073485699670278663246044447505961366508879978999298379412340238979620703603514629598884078334082 (-4527836862688959160014927327/1334638375000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 519534881014540507285276060854648468608449950392083675460516355298820896851494791779393473579914770304381458375512769050458764503588841235779966629060427826787071290427462897849359074430429378537548072584769325129344063868711488887837676493537410 (-2701680143819371164747800481/762650500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2969674931000816840808428385787493569958459081973136175509302146955959808736546566143691215979799829893677026751376355853922217085770574526635099429653224155302786911042606471774072836807996552889179989780687966630880324283779239016824378378444928 (-1304275055766971477352424029/381325250000000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2930647250900622195061836126855091271995612314286899034760928726125832814888685982835282960669797947956562773299310002704142162725023238797937652311969766903764537008955111382132340337958907798699891358652184596066067607239025862967652012885962880 (-843855849556679983599/250000000000000000000:ℚ) true)))))

private theorem localReplay458_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay458_model.capPower j) (localReplay458_model.caps j) (3:ℚ) := by
  decide +kernel

private def localReplay458_directCaps : Array ℕ := #[959560343581847237703229, 894639928527289294935102, 184733957101130540303957, 193246114784247678448, 5168459185607050841027, 158009236546952318881, 155668067900954424123681, 10898195350966351844067, 790526284053556221656, 21618030235416026491, 123171102209934148279687, 131704612450958393174924, 828320299101404475608419, 244856037496507906028611, 615297855795549158140428, 9341170644572941239383, 16971912197343905297070, 977061871990269892974275, 74718603758733281609957, 105682345999105099348203, 2309448734473639193479, 717927453374506578876163, 312855364370102249940519, 881685231607265315037, 561008730674728530743012, 1036110457813500178802036, 102828486655609782613042, 22388806037854842264507, 1006427827373202831592997, 2501791738774740031259, 1018188275135048419777530, 191739756301132357702763, 1024308342727906133386910, 226327851930773610812916, 4282640932965083872310, 649890141393245063529, 692263438200765948428, 1918806565543517724167, 187641480331794748972440, 1044244859399690094979618, 1043686340997128675959387, 116145586421366085699, 1063215444031237840214746, 9222438515775987720284, 196267766215485729269968, 79406020883429762028368, 1350847301279727668902, 1152703985570303954708678, 186925372297292056699329, 1151915890291430261685, 159541914338080982199, 1283063161807935318788643, 196543786057958437778, 336081977898387010664039, 973259663022965351671996, 140897606168542345397, 1011344515121454099069492, 12970658430898597705551, 105552208785177736718179, 7815805958284528557446, 125393230013891838980123, 1006562701163919073963736, 1018420012319908733267719, 391759854401967237942793, 9230058575660641852351, 251102584865533403863471, 4653014276805895581457, 191838042829060979520024, 363879984052478467989, 74604699591847800979, 1456657127966964978340757, 116308013787695513008, 2483738931134970132435, 137208837545890198690667, 229203957407754261207, 992278292022777201656496, 273447818651678530778, 260076296446864879530270, 15587988470601725313773, 204682951120372908486, 208164078450767917695282, 288850254260438148847, 265611713162515180583, 943288279803529388894208, 12089465833289133018864, 229114632508387861398, 207839026692155049644035, 1024250174245775500934421, 130585791481042082884106, 1044791938667107040939574, 51077444098526092994175, 61504140608421401332, 13987143117674101618973, 2312944537367671055367, 136142567694001226576, 177911669035145794997529, 132215549499729644515, 1042211159930472889346858, 964784987465902247273211, 999044806330735021634959, 17756544148665100252762, 118272762182334510360, 1061453761967879685731201, 58070038385779419266374, 934608190016303363220, 8334189444957442660714]

private def localReplay458_directCoeff (j : Fin 106) (i : Fin 3) : ℤ :=
  let code := localReplay458_supportWords[j.val/16]! >>> (86*(j.val%16))
  (((code >>> (2+28*i.val)) % (2^28)):ℤ)-100000000

private def localReplay458_directUpper (j : Fin 106) (i : Fin 3) : ℕ :=
  (localReplay458_directCaps[j.val]! >>> (27*i.val)) % (2^27)

private abbrev localReplay458_directValid (j : Fin 106) : Prop :=
  (∀ i : Fin 3, (localReplay458_directCoeff j i).natAbs≤100000000 ∧
    (localReplay458_directCoeff j i).natAbs^31≤(100000000:ℕ)^10*(localReplay458_directUpper j i)^21) ∧
  localReplay458_directUpper j 0 + localReplay458_directUpper j 1 + localReplay458_directUpper j 2≤100000000

private def localReplay458_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤106) (j : Fin n) :
    Fin 106 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay458_supportThrough32 : ∀ j : Fin 32,localReplay458_directValid (localReplay458_supportIndex 0 (by decide) j) := by
  decide +kernel

private theorem localReplay458_supportThrough64 : ∀ j : Fin 32,localReplay458_directValid (localReplay458_supportIndex 32 (by decide) j) := by
  decide +kernel

private theorem localReplay458_supportThrough96 : ∀ j : Fin 32,localReplay458_directValid (localReplay458_supportIndex 64 (by decide) j) := by
  decide +kernel

private theorem localReplay458_supportThrough106 : ∀ j : Fin 10,localReplay458_directValid (localReplay458_supportIndex 96 (by decide) j) := by
  decide +kernel

private theorem localReplay458_support_checked : ∀ j,localReplay458_directValid j := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay458_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay458_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h64 : j.val<64
  · let offset : Fin 32 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay458_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay458_supportThrough64 offset
    rwa [atIndex] at valid
  by_cases h96 : j.val<96
  · let offset : Fin 32 := ⟨j.val-64,by omega⟩
    have atIndex : localReplay458_supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := localReplay458_supportThrough96 offset
    rwa [atIndex] at valid
  by_cases h106 : j.val<106
  · let offset : Fin 10 := ⟨j.val-96,by omega⟩
    have atIndex : localReplay458_supportIndex 96 (by decide) offset=j := by
      apply Fin.ext
      change 96+(j.val-96)=j.val
      omega
    have valid := localReplay458_supportThrough106 offset
    rwa [atIndex] at valid
  omega

private def localReplay458_packedTree0 : ScopedClippedTree 106 18 :=
  .split 1 false
  (.split 1 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1131545353895277615347114437676608571643931121511459947432933684790726023352407487335050379488019479388559263962841726002729913895469226966959700015542820427606015344122343631473587351339275965520673318617313209954365675382071756579552570322583808 (-678414593214745375240588759/190662625000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2937954274701008720500625389758097423239624226025210595932170587392680877957236598259995834787667810943244082355818406905123703616517358349352350946990769759572357212233004543977783841799105295361382392281490087603535405585321420321066523135799426 (-12903433971414762182484689/3813252500000000000000000:ℚ) true)))
  (.split 1 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1240522641244755441149903966254176839153114049457935872939989137617668118694762941286487020668665305398271730633294163688266321827836969591982964030714958974529784280847198580910840519264886415481544741579258685982204960747315093439535312523886848 (-1356337197733446909178021089/381325250000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2943483413106297881253230990700007443347277493156346985698885360691817260209957400465548236525314886890543073026779576724949952493210557766231597623042346492365473171739634919708950747175678725027754261424508328548593968034565888898307382931710082 (-105943987476073217883/31250000000000000000:ℚ) true)))

private theorem localReplay458_packedTree0OK : localReplay458_packedTree0.check localReplay458_model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 1 false false)=true := by
  decide +kernel

private def localReplay458_packedTree1 : ScopedClippedTree 106 18 :=
  .split 1 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1688790851206282701694081672132224186076724080521404939818750400570730099313331332294994806676525855824143708223121816766936892347126438787043108167480606718615904506387551690497282096611478501385190085667871536506156858346105813544175677222027520 (-1779378198765441033693/500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2945247024783000988901144604535467913097701270174657798490634450659219186874840386904868865962214859556207195947886895181870327474576160218769506019541970282204147997356309278766902099628484093927172333682072597387538919092266443602599252945629314 (-1303586799438220606783249919/381325250000000000000000000:ℚ) true))

private theorem localReplay458_packedTree1OK : localReplay458_packedTree1.check localReplay458_model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private def localReplay458_packedTree2 : ScopedClippedTree 106 18 :=
  .split 1 false localReplay458_packedTree0 localReplay458_packedTree1

private theorem localReplay458_packedTree2OK : localReplay458_packedTree2.check localReplay458_model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay458_packedTree0OK,localReplay458_packedTree1OK⟩

private def localReplay458_packedTree3 : ScopedClippedTree 106 18 :=
  .split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1548091579163497365786018669721266039587934894531169925733542379763193025032335483403166880200585144756414144513551370282894852710942725924208018769053769810468278172902100194217864335891674297977848435969968430627136905856579704157756978822512904 (-722990052542694952083/203125000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1640503851658092426925916100838199225601002767906355674111480780325646924277835070517858634640995419990973480977018292227563508280906713859675862204511771252748221750079329983315290070549545397793536687873984714412602928050242444012940154691780873 (-35288568026158355132879256009/9914456500000000000000000000:ℚ) true))

private theorem localReplay458_packedTree3OK : localReplay458_packedTree3.check localReplay458_model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 false false).bisect 0 false false).bisect 1 false false)=true := by
  decide +kernel

private def localReplay458_packedTree4 : ScopedClippedTree 106 18 :=
  .split 1 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1157894924569400667762879379858807779439497879526014999334987647081290351787434847983339834299628992952710420530379584486223690700920577376912924947094031061077140511980308246329672860384111652509205429572628996486302137586246903077049462596665610 (-169654799445462792200221329/47665656250000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2902216790878675393733449035224712073298248265223764836264800031668445143383871692206089998777803301741242513231586600189759684741087259667372545636199360650292227640652886486725482379595922035203263725638497283393041383420750806582268039319179392 (-5431851982127675057/1625000000000000000:ℚ) true))

private theorem localReplay458_packedTree4OK : localReplay458_packedTree4.check localReplay458_model ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 false false).bisect 0 false false).bisect 1 false true).bisect 0 false false)=true := by
  decide +kernel

private def localReplay458_packedTree5 : ScopedClippedTree 106 18 :=
  .split 1 true
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 538614779187873085170680238139475448096428509464348666743128756681914363624046904435623227643479390406558109088690160968412844326290960985066728228443535077072945321875412749763300811141434297641876502236219811065554486686710126474204789864530050 (-134913132609773258200740903/38132525000000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2949851601312080938861597392977744346287635326464437898463875160500117682391156432026299980221480784263588497954753243071400305306570075215753628531812047594054507021544477732051376207001772180422430377645173854192715753025548785107141445445443712 (-424692786570834063/125000000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2899353321477587456441331658623242421654538409317114330390272917045453343528464323881917458859171204505503817320207980551032606794639239427291391016418687802201428994522153616677334133982478913977705762613694613285103801469896463721709491702321280 (-584391495263999037197/175000000000000000000:ℚ) true))

private theorem localReplay458_packedTree5OK : localReplay458_packedTree5.check localReplay458_model ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 false false).bisect 0 false false).bisect 1 false true).bisect 0 false true)=true := by
  decide +kernel

private def localReplay458_packedTree6 : ScopedClippedTree 106 18 :=
  .split 0 false localReplay458_packedTree4 localReplay458_packedTree5

private theorem localReplay458_packedTree6OK : localReplay458_packedTree6.check localReplay458_model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 false false).bisect 0 false false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay458_packedTree4OK,localReplay458_packedTree5OK⟩

private def localReplay458_packedTree7 : ScopedClippedTree 106 18 :=
  .split 1 false localReplay458_packedTree3 localReplay458_packedTree6

private theorem localReplay458_packedTree7OK : localReplay458_packedTree7.check localReplay458_model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay458_packedTree3OK,localReplay458_packedTree6OK⟩

private def localReplay458_packedTree8 : ScopedClippedTree 106 18 :=
  .split 2 true
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2482244430397731412433798332066238417835120223237306681987742838023342661028377074689573207251821437006407099944106741149441826237017569772069973746738554710068074326999956802097631612987711383327323044786590639421195667596587916015124764329767180 (-311095632387707722911/87500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1672556684473769614737927034204528007847301124500566368426146822574293196190554583647875702921554641952895631782480964334057160521870506439180168892286879978119729579300469255191474622757201953406645380427056210703420209354105399206705573431800076 (-1353521832727692654533730687/381325250000000000000000000:ℚ) true))

private theorem localReplay458_packedTree8OK : localReplay458_packedTree8.check localReplay458_model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 false false).bisect 0 false true)=true := by
  decide +kernel

private def localReplay458_packedTree9 : ScopedClippedTree 106 18 :=
  .split 0 false localReplay458_packedTree7 localReplay458_packedTree8

private theorem localReplay458_packedTree9OK : localReplay458_packedTree9.check localReplay458_model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay458_packedTree7OK,localReplay458_packedTree8OK⟩

private def localReplay458_packedTree10 : ScopedClippedTree 106 18 :=
  .split 1 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1263055789486378739245933763905653095518545757063425222981917303983104417531413913757897005347442972234433602786417817392631955725659258814723179468776666933097378813489807653911496758468153306092372887613942312066989952326791271860956844060967176 (-17643472164561195227091363957/4957228250000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 615574761736074402147789409678227161787166398344578245353757677920488773907480123169371470798906053075308747433008147169966167052989363276334797224995158132348676974254753607218970260593771860742343889056903412644579315978699006747550199772479748 (-168738553552979520148362477/47665656250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3001628577101804412133011553931400406205120479695586752881299947430483471109319752097445486553696425529948824445463504557330315982414489422826366712348278970187971575096514509921954296392390532030918477650742344588958967177036540915687346405056640 (-1318309031434789883649069411/381325250000000000000000000:ℚ) true))))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2945523200396406518250578146056757993095669255088289501461635308404427549997117035951522065422895869690013745769305904283787989157997818124972038962359073485699670278663246044447505961366508879978999298379412340238979620703603514629598884078334082 (-4527836862688959160014927327/1334638375000000000000000000:ℚ) true))

private theorem localReplay458_packedTree10OK : localReplay458_packedTree10.check localReplay458_model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 false true).bisect 0 false false)=true := by
  decide +kernel

private def localReplay458_packedTree11 : ScopedClippedTree 106 18 :=
  .split 1 true
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 519534881014540507285276060854648468608449950392083675460516355298820896851494791779393473579914770304381458375512769050458764503588841235779966629060427826787071290427462897849359074430429378537548072584769325129344063868711488887837676493537410 (-2701680143819371164747800481/762650500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2969674931000816840808428385787493569958459081973136175509302146955959808736546566143691215979799829893677026751376355853922217085770574526635099429653224155302786911042606471774072836807996552889179989780687966630880324283779239016824378378444928 (-1304275055766971477352424029/381325250000000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2930647250900622195061836126855091271995612314286899034760928726125832814888685982835282960669797947956562773299310002704142162725023238797937652311969766903764537008955111382132340337958907798699891358652184596066067607239025862967652012885962880 (-843855849556679983599/250000000000000000000:ℚ) true))

private theorem localReplay458_packedTree11OK : localReplay458_packedTree11.check localReplay458_model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 false true).bisect 0 false true)=true := by
  decide +kernel

private def localReplay458_packedTree12 : ScopedClippedTree 106 18 :=
  .split 0 false localReplay458_packedTree10 localReplay458_packedTree11

private theorem localReplay458_packedTree12OK : localReplay458_packedTree12.check localReplay458_model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay458_packedTree10OK,localReplay458_packedTree11OK⟩

private def localReplay458_packedTree13 : ScopedClippedTree 106 18 :=
  .split 1 false localReplay458_packedTree9 localReplay458_packedTree12

private theorem localReplay458_packedTree13OK : localReplay458_packedTree13.check localReplay458_model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay458_packedTree9OK,localReplay458_packedTree12OK⟩

private def localReplay458_packedTree14 : ScopedClippedTree 106 18 :=
  .split 0 false localReplay458_packedTree2 localReplay458_packedTree13

private theorem localReplay458_packedTree14OK : localReplay458_packedTree14.check localReplay458_model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay458_packedTree2OK,localReplay458_packedTree13OK⟩

private theorem localReplay458_tree_checked : localReplay458_tree.check localReplay458_model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 false true).bisect 2 false true)=true := by
  rw [show localReplay458_tree=localReplay458_packedTree14 from rfl]
  exact localReplay458_packedTree14OK

private theorem localReplay458_scoped_sound_of_rows {n ns nc : ℕ} {M : ClippedChartReplay n ns nc 0}
    {p : ℝ} {a : ℚ} {X : Matrix3} (base : ClippedRowsHold M p a X) {R : RatioRanges}
    (hR : R.Contains X M.core.orders M.core.signs) (localReplay458_tree : ScopedClippedTree ns nc)
    (banks : localReplay458_tree.BanksSound M p X R) (checking : localReplay458_tree.check M R=true) : False := by
  induction localReplay458_tree generalizing R with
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

private theorem localReplay458_numeric300Collision51ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTfbfjGrouped4Support16 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay458_model.core.parameters p X localReplay458_model.core.orders localReplay458_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay458_model.core.signs i (localReplay458_model.core.orders i 0))
    (bank : localReplay458_tree.BanksSound localReplay458_model p X (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 false true).bisect 2 false true))
    (ranges : (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 false true).bisect 2 false true).Contains X localReplay458_model.core.orders localReplay458_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(3 : ℝ) by norm_num).trans_le hL
  have hCore : ClippedRowsHold localReplay458_model p (3:ℚ) X := by
    refine ⟨chart,by norm_num,(by simpa using hL),localReplay458_cap_checked,mainPos,fun j => Fin.elim0 j,?_,?_⟩
    · simp only [localReplay458_model,asRow,Row.eval]
      simp
    · intro j
      apply lpSupportRow_of_norm_support
      intro x
      have h := localReplay458_support_checked j
      have power (i : Fin 3) :
          (localReplay458_directCoeff j i).natAbs^31 * (100000000:ℕ)^21 ≤
            (localReplay458_directUpper j i)^21 * (100000000:ℕ)^31 := by
        have H := Nat.mul_le_mul_right ((100000000:ℕ)^21) (h.1 i).2
        convert H using 1
        rw [show (31:ℕ)=10+21 from rfl,pow_add]
        ac_rfl
      have bound := integer_support_interval (b := (31/10:ℝ)) (m := 31) (n := 21) (D := 100000000)
        (by norm_num) (by norm_num) pPositive (by norm_num) hU (by norm_num)
        (localReplay458_directCoeff j) (localReplay458_directUpper j) (fun i => (h.1 i).1) power h.2 x
      change (∑ i : Fin 3, (((localReplay458_directCoeff j i : ℚ)/100000000 : ℚ) : ℝ)*x i) ≤ lpNorm p x
      norm_num only [Nat.cast_ofNat] at bound
      simpa only [Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat] using bound
  exact localReplay458_scoped_sound_of_rows hCore ranges localReplay458_tree bank localReplay458_tree_checked

theorem exclude300Collision51ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTfbfjGrouped4Support16 {p : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
    (ordered : OrderedChart p (localReplay458_model.core.parameters.k:ℝ) (localReplay458_model.core.parameters.A:ℝ)
      (localReplay458_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay458_model.core.orders localReplay458_model.core.signs)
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
    (region : (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 false true).bisect 2 false true).Contains (pairOrbitRow P) localReplay458_model.core.orders localReplay458_model.core.signs) : False := by
  have hA : (localReplay458_model.core.parameters.A:ℝ)<3 := by
    change (((2525301/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<localReplay458_model.core.parameters.k := by
    change (1:ℝ)<(((27331/25000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<localReplay458_model.core.parameters.d := by
    change (0:ℝ)<(((693361/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay458_model.core.parameters.firstTail:ℝ)=(251984209979/200000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)=(251984209979/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay458_model.core.parameters.firstTail:ℝ)+(localReplay458_model.core.parameters.secondTail:ℝ)=(576899828123/400000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)+(((14586281633/80000000000:ℚ):ℚ):ℝ)=(576899828123/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (3 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(251984209979/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(3:ℚ)) ⟨251984209979, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(576899828123/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(3:ℚ)) ⟨576899828123, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay458_model.core.signs i (localReplay458_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply localReplay458_numeric300Collision51ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTfbfjGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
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

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000

theorem exclude300Collision51ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportCover {p : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
    (ordered : OrderedChart p (((27331/25000:ℚ):ℚ):ℝ) (((2525301/1000000:ℚ):ℚ):ℝ)
      (((693361/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,true,false],![false,true,false]])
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
    (region : (tailRatioRanges (1:ℚ)).Contains (pairOrbitRow P) ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,true,false],![false,true,false]]) : False := by
  rcases (tailRatioRanges (1:ℚ)).covers_bisection region 1 false with region | region
  · exact exclude300Collision51ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTeGrouped4Support16 P hL hU ordered floor pairFloor0 pairFloor1 pairFloor2 region
  · rcases ((tailRatioRanges (1:ℚ)).bisect 1 false true).covers_bisection region 0 false with region | region
    · exact exclude300Collision51ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTfaGrouped4Support16 P hL hU ordered floor pairFloor0 pairFloor1 pairFloor2 region
    · rcases (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).covers_bisection region 1 false with region | region
      · exact exclude300Collision51ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTfbeGrouped4Support16 P hL hU ordered floor pairFloor0 pairFloor1 pairFloor2 region
      · rcases ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 false true).covers_bisection region 2 false with region | region
        · exact exclude300Collision51ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTfbfiGrouped4Support16 P hL hU ordered floor pairFloor0 pairFloor1 pairFloor2 region
        · exact exclude300Collision51ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportTfbfjGrouped4Support16 P hL hU ordered floor pairFloor0 pairFloor1 pairFloor2 region

end HlawkaSchatten.MiddlePrimal
end

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6
open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal.PortableBridgePair51

set_option autoImplicit false

def indices : Fin 1 → Fin 409 := ![51]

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
      (representativePattern (51 : Fin 409)).1 (representativePattern (51 : Fin 409)).2 at fixed
    change (tailRatioRanges (1 : ℚ)).Contains (pairOrbitRow P) (representativePattern (51 : Fin 409)).1 (representativePattern (51 : Fin 409)).2 at ranges
    have pattern : representativePattern (51 : Fin 409) = (![![0,1,2],![0,1,2],![1,2,0]], ![![true,true,true],![true,true,false],![false,true,false]]) := by decide +kernel
    rw [pattern] at fixed ranges
    exact exclude300Collision51ScopedP3D1To31D10FloorPairDeficitRow63D1000DirectSupportCover P ha hb
      (by simpa only [Rat.cast_div, Rat.cast_ofNat] using fixed) floor pairFloor0 pairFloor1 pairFloor2 ranges

end HlawkaSchatten.MiddlePrimal.PortableBridgePair51

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal

theorem solution (p : ℝ) (ha : 3 ≤ p) (hb : p ≤ 31/10) (j : Fin 1) :
    Lower300Adverse p ((![51] : Fin 1 → Fin 409) j) := by
  intro κ P _ state chart
  exact PortableBridgePair51.exclude j ha hb state chart

#print axioms solution
