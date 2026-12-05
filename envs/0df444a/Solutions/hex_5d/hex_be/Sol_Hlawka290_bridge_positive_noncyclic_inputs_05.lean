-- Prove2me | solution 1 for Hlawka290.bridge_positive_noncyclic_inputs_05
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-05T02:18:04.711673+00:00
-- url     : https://prove2.me/submissions/f555d104-f83c-49ae-bffc-cc82893e1191

import Definitions.hex_cb.hex_67.Def_Hlawka300BridgePositiveStationaryCommon
import Theorems.hex_da.hex_74.Thm_Hlawka290_bridge_stationary_row_floor

set_option Elab.async false

section
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold Set

namespace HlawkaSchatten.MiddlePrimal

set_option maxHeartbeats 14000000
set_option maxRecDepth 12000
set_option Elab.async false

private theorem anchorFacts :
    (55517/50000 : ℝ)<cyclicRatio (61/20 : ℝ) (86099/100000 : ℝ) ∧
    scalarEnvelope (61/20 : ℝ) (821631/1000000 : ℝ)<cyclicRatio (61/20 : ℝ) (86099/100000 : ℝ) ∧
    (10899/15625 : ℝ)*(3:ℝ)^(1/(61/20 : ℝ))≤1 := by
  let v0 : ℝ := (61/20 : ℝ)
  have h0 : (⟨(61/20:ℚ), (61/20:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (61/20:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := (86099/100000 : ℝ)
  have h8 : (⟨(86099/100000:ℚ), (86099/100000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (86099/100000:ℚ)
  let v10 : ℝ := (13901/100000 : ℝ)
  have h10 : (⟨(13901/100000:ℚ), (13901/100000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (13901/100000:ℚ)
  let v12 : ℝ := (113901/100000 : ℝ)
  have h12 : (⟨(113901/100000:ℚ), (113901/100000:ℚ)⟩ : RatInterval).Contains v12 := by simpa [v12,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (113901/100000:ℚ)
  let v14 : ℝ := 1/v0
  have h14 : (⟨(20/61:ℚ), (20/61:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h0 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := (821631/1000000 : ℝ)
  have h16 : (⟨(821631/1000000:ℚ), (821631/1000000:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (821631/1000000:ℚ)
  let v18 : ℝ := v8 ^ v0
  have h18 : (⟨(316748255567/500000000000:ℚ), (6334965111343/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (86099/100000:ℚ) (6334965111340,6334965111343)) (right:=powerIntervalFromScaled (86099/100000:ℚ) (6334965111340,6334965111343)) h8 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 ^ v0
  have h20 : (⟨(24338310767/10000000000000:ℚ), (2433831077/1000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13901/100000:ℚ) (24338310767,24338310770)) (right:=powerIntervalFromScaled (13901/100000:ℚ) (24338310767,24338310770)) h10 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ v0
  have h22 : (⟨(82821193907309/10000000000000:ℚ), (5176324619207/625000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (82821193907309,82821193907312)) (right:=powerIntervalFromScaled (2:ℚ) (82821193907309,82821193907312)) h4 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v16 ^ v0
  have h24 : (⟨(2746213485431/5000000000000:ℚ), (1098485394173/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (821631/1000000:ℚ) (5492426970862,5492426970865)) (right:=powerIntervalFromScaled (821631/1000000:ℚ) (5492426970862,5492426970865)) h16 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v18 + v4
  have h26 : (⟨(1316748255567/500000000000:ℚ), (26334965111343/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h18 h4) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v4 * v20
  have h28 : (⟨(24338310767/5000000000000:ℚ), (2433831077/500000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v28 + v22
  have h30 : (⟨(82869870528843/10000000000000:ℚ), (20717467632213/2500000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_add h28 h22) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v2 + v24
  have h32 : (⟨(7746213485431/5000000000000:ℚ), (3098485394173/2000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h2 h24) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 / v4
  have h34 : (⟨(7746213485431/10000000000000:ℚ), (7746213485433/10000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h32 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v26 ^ v14
  have h36 : (⟨(2747322133143/2000000000000:ℚ), (6868305332859/5000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1316748255567/500000000000:ℚ) (13736610665715,13736610665718)) (right:=powerIntervalFromScaled (26334965111343/10000000000000:ℚ) (13736610665715,13736610665718)) h26 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v30 ^ v14
  have h38 : (⟨(20003853215837/10000000000000:ℚ), (125024082599/62500000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (82869870528843/10000000000000:ℚ) (20003853215837,20003853215840)) (right:=powerIntervalFromScaled (20717467632213/2500000000000:ℚ) (20003853215837,20003853215840)) h30 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v34 ^ v14
  have h40 : (⟨(9196781937567/10000000000000:ℚ), (9196781937571/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7746213485431/10000000000000:ℚ) (9196781937567,9196781937570)) (right:=powerIntervalFromScaled (7746213485433/10000000000000:ℚ) (9196781937568,9196781937571)) h34 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v36
  have h42 : (⟨(291248746909/200000000000:ℚ), (14562437345457/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v6 ^ v14
  have h44 : (⟨(14336171848731/10000000000000:ℚ), (7168085924367/5000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14336171848731,14336171848734)) (right:=powerIntervalFromScaled (3:ℚ) (14336171848731,14336171848734)) h6 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 * v12
  have h46 : (⟨(16329043097423/10000000000000:ℚ), (16329043097427/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h44 h12) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v46 / v6
  have h48 : (⟨(5443014365807/10000000000000:ℚ), (5443014365809/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v48 / v36
  have h50 : (⟨(396241438173/1000000000000:ℚ), (3962414381733/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h48 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v4 - v42
  have h52 : (⟨(5437562654543/10000000000000:ℚ), (108751253091/200000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 h42) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v2 - v40
  have h54 : (⟨(803218062429/10000000000000:ℚ), (803218062433/10000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h40) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v2 - v50
  have h56 : (⟨(6037585618267/10000000000000:ℚ), (603758561827/1000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v56 / v52
  have h58 : (⟨(1387934724121/1250000000000:ℚ), (11103477792989/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h52 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v2 - v16
  have h60 : (⟨(178369/1000000:ℚ), (178369/1000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h16) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v4 * v54
  have h62 : (⟨(803218062429/5000000000000:ℚ), (803218062433/5000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h54) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v60 / v62
  have h64 : (⟨(138792477677/125000000000:ℚ), (1387924776777/1250000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h60 h62 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h58Lo : (1387934724121/1250000000000 : ℝ)≤v58 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h58.1
  have h64Hi : v64≤(1387924776777/1250000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h64.2
  have h44Hi : v44≤(7168085924367/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  rw [cyclicRatio_eq_normalized (by norm_num : (0:ℝ)<(86099/100000 : ℝ))]
  refine ⟨?_,?_,?_⟩
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86099/100000 : ℝ)|=(13901/100000 : ℝ) by norm_num, show |(2:ℝ)-(86099/100000 : ℝ)|=(113901/100000 : ℝ) by norm_num] using ((by norm_num : (55517/50000 : ℝ)<(1387934724121/1250000000000 : ℝ)).trans_le h58Lo)
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86099/100000 : ℝ)|=(13901/100000 : ℝ) by norm_num, show |(2:ℝ)-(86099/100000 : ℝ)|=(113901/100000 : ℝ) by norm_num] using (h64Hi.trans_lt ((by norm_num : (1387924776777/1250000000000 : ℝ)<(1387934724121/1250000000000 : ℝ)).trans_le h58Lo))
  · have H := mul_le_mul_of_nonneg_left h44Hi (by norm_num : (0:ℝ)≤(10899/15625 : ℝ))
    exact H.trans (by norm_num)
private theorem rateCell0 (p : ℝ) (ha : (61/20 : ℝ)≤p) (hb : p≤(153/50 : ℝ)) :
    0<affineScalarQ (61/20 : ℝ) (821631/1000000 : ℝ) (0 : ℝ) p ∧ normalizedCyclicB p (86099/100000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (61/20 : ℝ) (821631/1000000 : ℝ) (0 : ℝ) p)<1 ∧
    (0 : ℝ)≤scaledCyclicExponentRate p (86099/100000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (61/20 : ℝ) (821631/1000000 : ℝ) (0 : ℝ) p) (0 : ℝ)≤scaledCyclicExponentRate p (86099/100000 : ℝ) := by
  have hpI : (⟨(61/20:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (86099/100000 : ℝ)
  have h6 : (⟨(86099/100000:ℚ), (86099/100000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (86099/100000:ℚ)
  let v8 : ℝ := (13901/100000 : ℝ)
  have h8 : (⟨(13901/100000:ℚ), (13901/100000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (13901/100000:ℚ)
  let v10 : ℝ := (113901/100000 : ℝ)
  have h10 : (⟨(113901/100000:ℚ), (113901/100000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (113901/100000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(50/153:ℚ), (20/61:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (821631/1000000 : ℝ)
  have h14 : (⟨(821631/1000000:ℚ), (821631/1000000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (821631/1000000:ℚ)
  let v16 : ℝ := (0 : ℝ)
  have h16 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v18 : ℝ := (20/61 : ℝ)
  have h18 : (⟨(20/61:ℚ), (20/61:ℚ)⟩ : RatInterval).Contains v18 := by simpa [v18,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (20/61:ℚ)
  let v20 : ℝ := v18 - v12
  have h20 : (⟨(0:ℚ), (10/9333:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v16 * v20
  have h22 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v14 - v22
  have h24 : (⟨(821631/1000000:ℚ), (821631/1000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v6 ^ p
  have h26 : (⟨(3162745254957/5000000000000:ℚ), (6334965111343/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (86099/100000:ℚ) (6325490509914,6334965111343)) (right:=powerIntervalFromScaled (86099/100000:ℚ) (6325490509914,6334965111343)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v8 ^ p
  have h28 : (⟨(23862772047/10000000000000:ℚ), (2433831077/1000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13901/100000:ℚ) (23862772047,24338310770)) (right:=powerIntervalFromScaled (13901/100000:ℚ) (23862772047,24338310770)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v2 ^ p
  have h30 : (⟨(82821193907309/10000000000000:ℚ), (83397260867291/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (82821193907309,83397260867291)) (right:=powerIntervalFromScaled (2:ℚ) (82821193907309,83397260867291)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 ^ p
  have h32 : (⟨(5481646928103/10000000000000:ℚ), (1098485394173/2000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (821631/1000000:ℚ) (5481646928103,5492426970865)) (right:=powerIntervalFromScaled (821631/1000000:ℚ) (5481646928103,5492426970865)) h24 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v26 + v2
  have h34 : (⟨(13162745254957/5000000000000:ℚ), (26334965111343/10000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_add h26 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v2 * v28
  have h36 : (⟨(23862772047/5000000000000:ℚ), (2433831077/500000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v36 + v30
  have h38 : (⟨(82868919451403/10000000000000:ℚ), (83445937488831/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h36 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v0 + v32
  have h40 : (⟨(15481646928103/10000000000000:ℚ), (3098485394173/2000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h32) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v40 / v2
  have h42 : (⟨(7740823464051/10000000000000:ℚ), (7746213485433/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h40 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v34 ^ v12
  have h44 : (⟨(6860376274679/5000000000000:ℚ), (6868305332859/5000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13162745254957/5000000000000:ℚ) (13720752549358,13734990123056)) (right:=powerIntervalFromScaled (26334965111343/10000000000000:ℚ) (13722366121467,13736610665718)) h34 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v38 ^ v12
  have h46 : (⟨(19958504610813/10000000000000:ℚ), (80197357089/40000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (82868919451403/10000000000000:ℚ) (19958504610813,20003777943621)) (right:=powerIntervalFromScaled (83445937488831/10000000000000:ℚ) (20003814098512,20049339272250)) h38 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v42 ^ v12
  have h48 : (⟨(4597341647059/5000000000000:ℚ), (919929881777/1000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7740823464051/10000000000000:ℚ) (9194683294118,9197206459393)) (right:=powerIntervalFromScaled (7746213485433/10000000000000:ℚ) (9196781937568,9199298817770)) h42 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v46 / v44
  have h50 : (⟨(14529424394783/10000000000000:ℚ), (7306209772433/5000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v4 ^ v12
  have h52 : (⟨(14319306287399/10000000000000:ℚ), (7168085924367/5000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14319306287399,14336171848734)) (right:=powerIntervalFromScaled (3:ℚ) (14319306287399,14336171848734)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 * v10
  have h54 : (⟨(1630983305441/1000000000000:ℚ), (16329043097427/10000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h52 h10) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v4
  have h56 : (⟨(679576377267/1250000000000:ℚ), (5443014365809/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v56 / v44
  have h58 : (⟨(3957752862359/10000000000000:ℚ), (3966994045137/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v2 - v50
  have h60 : (⟨(2693790227567/5000000000000:ℚ), (5470575605217/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v0 - v48
  have h62 : (⟨(80070118223/1000000000000:ℚ), (402658352941/5000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h48) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := Real.log v6
  have h64 : (⟨(-748361945119/5000000000000:ℚ), (-1496723890237/10000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_log_of_witnesses h6 ⟨86099, 50000, -1⟩ ⟨86099, 50000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := v26 * v64
  have h66 : (⟨(-474084681299/5000000000000:ℚ), (-189350255273/2000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := p * v66
  have h68 : (⟨(-58027964991/200000000000:ℚ), (-2887591392913/10000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h66) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v68 / v34
  have h70 : (⟨(-1102125048139/10000000000000:ℚ), (-1096485748397/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h68 h34 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := Real.log v34
  have h72 : (⟨(2419881494269/2500000000000:ℚ), (4841562175693/5000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_log_of_witnesses h34 ⟨13162745254957, 10000000000000, 1⟩ ⟨26334965111343, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v70 - v72
  have h74 : (⟨(-431409975981/400000000000:ℚ), (-10776011725473/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h70 h72) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := Real.log v8
  have h76 : (⟨(-4933023514983/2500000000000:ℚ), (-19732094059931/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_log_of_witnesses h8 ⟨13901, 12500, -3⟩ ⟨13901, 12500, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v28 * v76
  have h78 : (⟨(-24012291869/5000000000000:ℚ), (-2942890391/625000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v2 * v78
  have h80 : (⟨(-24012291869/2500000000000:ℚ), (-2942890391/312500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h78) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := Real.log v2
  have h82 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 * v82
  have h84 : (⟨(1793977407733/312500000000:ℚ), (5780657623659/1000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v80 + v84
  have h86 : (⟨(2865561393999/500000000000:ℚ), (28856201872039/5000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_add h80 h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := p * v86
  have h88 : (⟨(174799245033939/10000000000000:ℚ), (176599955456879/10000000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h86) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := v88 / v38
  have h90 : (⟨(20947603957033/10000000000000:ℚ), (21310758801489/10000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h88 h38 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := Real.log v38
  have h92 : (⟨(10573374913507/5000000000000:ℚ), (2652017342437/1250000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_log_of_witnesses h38 ⟨82868919451403, 80000000000000, 3⟩ ⟨83445937488831, 80000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := v90 - v92
  have h94 : (⟨(-268534782463/10000000000000:ℚ), (6560358979/400000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h90 h92) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := Real.log v4
  have h96 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v96 + v74
  have h98 : (⟨(50218371789/2500000000000:ℚ), (210111161209/10000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_add h96 h74) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v58 * v98
  have h100 : (⟨(19875190469/2500000000000:ℚ), (41675486267/5000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h98) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v100 * v60
  have h102 : (⟨(8566335017/2000000000000:ℚ), (22798889851/5000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h100 h60) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v0 - v58
  have h104 : (⟨(6033005954863/10000000000000:ℚ), (6042247137641/10000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h58) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v104 * v50
  have h106 : (⟨(1753122077889/2000000000000:ℚ), (4414592508449/5000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h50) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v94 - v74
  have h108 : (⟨(1050747694301/1000000000000:ℚ), (5474629187/5000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h94 h74) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v106 * v108
  have h110 : (⟨(184208898117/200000000000:ℚ), (9667302798187/10000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h106 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v102 + v110
  have h112 : (⟨(1850655316187/2000000000000:ℚ), (9712900577889/10000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_add h102 h110) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v60 * v60
  have h114 : (⟨(1451301158027/5000000000000:ℚ), (74817993631/250000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := v112 / v114
  have h116 : (⟨(30919288702701/10000000000000:ℚ), (6692546563591/2000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h112 h114 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := Real.log v24
  have h118 : (⟨(-491159724559/2500000000000:ℚ), (-392927779647/2000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_log_of_witnesses h24 ⟨821631, 500000, -1⟩ ⟨821631, 500000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := v32 * v118
  have h120 : (⟨(-1079063567269/10000000000000:ℚ), (-538472839067/5000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h32 h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p * v120
  have h122 : (⟨(-825483628961/2500000000000:ℚ), (-821171079577/2500000000000:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h120) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := p - v0
  have h124 : (⟨(41/20:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v24 ^ v124
  have h126 : (⟨(6671665173421/10000000000000:ℚ), (3342392735221/5000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (821631/1000000:ℚ) (6671665173421,6684785470442)) (right:=powerIntervalFromScaled (821631/1000000:ℚ) (6671665173421,6684785470442)) h24 h124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v16 * v126
  have h128 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v122 - v128
  have h130 : (⟨(-825483628961/2500000000000:ℚ), (-821171079577/2500000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h122 h128) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v2 * v42
  have h132 : (⟨(7740823464051/5000000000000:ℚ), (7746213485433/5000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h42) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := v130 / v132
  have h134 : (⟨(-66650178821/312500000000:ℚ), (-265023382431/1250000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h130 h132 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := Real.log v42
  have h136 : (⟨(-2560770203473/10000000000000:ℚ), (-79806547359/312500000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_log_of_witnesses h42 ⟨7740823464051, 5000000000000, -1⟩ ⟨7746213485433, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v134 - v136
  have h138 : (⟨(6578184269/156250000000:ℚ), (17623325761/400000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h134 h136) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v16 * v62
  have h140 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h62) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v0 - v24
  have h142 : (⟨(178369/1000000:ℚ), (178369/1000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h24) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v48
  have h144 : (⟨(205005808061/1250000000000:ℚ), (1640869730827/10000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h48) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v144 * v138
  have h146 : (⟨(69046578259/10000000000000:ℚ), (14458790899/2000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h144 h138) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v140 + v146
  have h148 : (⟨(69046578259/10000000000000:ℚ), (14458790899/2000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_add h140 h146) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v62 * v62
  have h150 : (⟨(32056119161/5000000000000:ℚ), (32426749839/5000000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h62 h62) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v2 * v150
  have h152 : (⟨(32056119161/2500000000000:ℚ), (32426749839/2500000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h150) (by decide +kernel) (by decide +kernel)
  let v154 : ℝ := v148 / v152
  have h154 : (⟨(53232731157/100000000000:ℚ), (5638077564217/10000000000000:ℚ)⟩ : RatInterval).Contains v154 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h148 h152 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h24Lo : (821631/1000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  have h50Hi : v50≤(7306209772433/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h50.2
  have h48Hi : v48≤(919929881777/1000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h116Lo : (30919288702701/10000000000000 : ℝ)≤v116 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h116.1
  have h154Hi : v154≤(5638077564217/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h154.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86099/100000 : ℝ)|=(13901/100000 : ℝ) by norm_num, show |(2:ℝ)-(86099/100000 : ℝ)|=(113901/100000 : ℝ) by norm_num, show (1:ℝ)/(61/20 : ℝ)=(20/61 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(821631/1000000 : ℝ)).trans_le h24Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86099/100000 : ℝ)|=(13901/100000 : ℝ) by norm_num, show |(2:ℝ)-(86099/100000 : ℝ)|=(113901/100000 : ℝ) by norm_num, show (1:ℝ)/(61/20 : ℝ)=(20/61 : ℝ) by norm_num] using (h50Hi.trans_lt (by norm_num : (7306209772433/5000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86099/100000 : ℝ)|=(13901/100000 : ℝ) by norm_num, show |(2:ℝ)-(86099/100000 : ℝ)|=(113901/100000 : ℝ) by norm_num, show (1:ℝ)/(61/20 : ℝ)=(20/61 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (919929881777/1000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86099/100000 : ℝ)|=(13901/100000 : ℝ) by norm_num, show |(2:ℝ)-(86099/100000 : ℝ)|=(113901/100000 : ℝ) by norm_num, show (1:ℝ)/(61/20 : ℝ)=(20/61 : ℝ) by norm_num] using ((by norm_num : (0 : ℝ)≤(30919288702701/10000000000000 : ℝ)).trans h116Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86099/100000 : ℝ)|=(13901/100000 : ℝ) by norm_num, show |(2:ℝ)-(86099/100000 : ℝ)|=(113901/100000 : ℝ) by norm_num, show (1:ℝ)/(61/20 : ℝ)=(20/61 : ℝ) by norm_num] using (h154Hi.trans ((by norm_num : (5638077564217/10000000000000 : ℝ)≤(30919288702701/10000000000000 : ℝ)).trans h116Lo))
theorem affine_scalar_bandLower300Noncyclic61d20To153d50 (p : ℝ) (ha : (61/20 : ℝ)≤p) (hb : p≤(153/50 : ℝ)) :
    1<affineFrameK (61/20 : ℝ) (55517/50000 : ℝ) (0 : ℝ) p ∧ affineFrameK (61/20 : ℝ) (55517/50000 : ℝ) (0 : ℝ) p<cyclicConstant p ∧
    0<affineScalarQ (61/20 : ℝ) (821631/1000000 : ℝ) (0 : ℝ) p ∧ affineScalarQ (61/20 : ℝ) (821631/1000000 : ℝ) (0 : ℝ) p<1 ∧ scalarEnvelope p (affineScalarQ (61/20 : ℝ) (821631/1000000 : ℝ) (0 : ℝ) p)<cyclicConstant p ∧
    (10899/15625 : ℝ)*(3:ℝ)^(1/p)≤1 := by
  have hRates : ∀ x ∈ Icc (61/20 : ℝ) (153/50 : ℝ),
      0<affineScalarQ (61/20 : ℝ) (821631/1000000 : ℝ) (0 : ℝ) x ∧
      normalizedCyclicB x (86099/100000 : ℝ)<2 ∧
      scalarEnvelopeRoot x (affineScalarQ (61/20 : ℝ) (821631/1000000 : ℝ) (0 : ℝ) x)<1 ∧
      (0 : ℝ)≤scaledCyclicExponentRate x (86099/100000 : ℝ) ∧
      scaledEnvelopeExponentRate x (affineScalarQ (61/20 : ℝ) (821631/1000000 : ℝ) (0 : ℝ) x) (0 : ℝ)≤
        scaledCyclicExponentRate x (86099/100000 : ℝ) := by
    intro x hx
    exact rateCell0 x hx.1 hx.2
  obtain ⟨hK,hE⟩ := affine_frame_scalar_bounds_of_rates (by norm_num) (by norm_num) (by norm_num)
    ⟨ha,hb⟩ anchorFacts.1 anchorFacts.2.1 hRates
  have hInv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<(61/20 : ℝ)) ha
  have hChange := sub_nonneg.mpr hInv
  have hQ := (hRates p ⟨ha,hb⟩).1
  have hPow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) hInv
  refine ⟨?_,hK,hQ,?_,hE,?_⟩
  · unfold affineFrameK
    linarith only [hChange]
  · unfold affineScalarQ
    linarith only [hChange]
  · exact (mul_le_mul_of_nonneg_left hPow (by norm_num : (0:ℝ)≤(10899/15625 : ℝ))).trans anchorFacts.2.2

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten.Threshold

namespace HlawkaSchatten.DiagonalConstruction

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private theorem cyclicSlopeBound0 (t : ℝ) (htI : (⟨(1/2:ℚ), (11/16:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(-81993485893/312500000000:ℚ), (-38144907967/5000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (153/50 : ℝ) (111387/100000 : ℝ) t) := by
  let p : ℝ := (153/50 : ℝ)
  have hpI : (⟨(153/50:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(153/50 : ℝ) := by norm_num
  let v0 : ℝ := (111387/100000 : ℝ)
  have h0 : (⟨(111387/100000:ℚ), (111387/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (111387/100000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(50/153:ℚ), (50/153:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(5/16:ℚ), (1/2:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(5/16:ℚ), (1/2:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(239816029831/2000000000000:ℚ), (1588636271213/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/2:ℚ) (1199080149155,1199080149158)) (right:=powerIntervalFromScaled (11/16:ℚ) (3177272542423,3177272542426)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(4239816029831/2000000000000:ℚ), (11588636271213/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(12783198947489/10000000000000:ℚ), (1645172446459/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4239816029831/2000000000000:ℚ) (12783198947489,12783198947492)) (right:=powerIntervalFromScaled (11588636271213/5000000000000:ℚ) (13161379571669,13161379571672)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(142302021857/5000000000000:ℚ), (599540074579/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/16:ℚ) (284604043714,284604043717)) (right:=powerIntervalFromScaled (1/2:ℚ) (1199080149155,1199080149158)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(142302021857/2500000000000:ℚ), (599540074579/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(10424657608411/1250000000000:ℚ), (83397260867291/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) (right:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(20991617238679/2500000000000:ℚ), (85795421165607/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(10022253726481/5000000000000:ℚ), (4037231252971/2000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (20991617238679/2500000000000:ℚ) (20044507452962,20044507452965)) (right:=powerIntervalFromScaled (85795421165607/10000000000000:ℚ) (20186156264852,20186156264855)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(14319306287399/10000000000000:ℚ), (7159653143701/5000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) (right:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(111387/50000:ℚ), (111387/50000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(61387/50000:ℚ), (61387/50000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(103/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(299770037289/1250000000000:ℚ), (2310743667219/5000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/2:ℚ) (2398160298312,2398160298315)) (right:=powerIntervalFromScaled (11/16:ℚ) (4621487334435,4621487334438)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(518235894929/312500000000:ℚ), (1100628946999/625000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12783198947489/10000000000000:ℚ) (16583548637728,16583548637731)) (right:=powerIntervalFromScaled (1645172446459/1250000000000:ℚ) (17610063151981,17610063151984)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(1361812435091/10000000000000:ℚ), (278679035193/1000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(-1/2:ℚ), (-5/16:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (1/2 : ℝ)
  have h46 : (⟨(1/2:ℚ), (1/2:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/2:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(299770037289/1250000000000:ℚ), (479632059663/2000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/2:ℚ) (2398160298312,2398160298315)) (right:=powerIntervalFromScaled (1/2:ℚ) (2398160298312,2398160298315)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v52 : ℝ := v50 - v48
  have h52 : (⟨(-479632059663/2000000000000:ℚ), (-299770037289/1250000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h48) (by decide +kernel) (by decide +kernel)
  have h52SignedLo : signedNormPower p (-1/2 : ℝ)=v52 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v52,v48,v36,v46,v2,v50]
  have h52Lo : (-479632059663/2000000000000 : ℝ)≤v52 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h52.1
  let v58 : ℝ := (5/16 : ℝ)
  have h58 : (⟨(5/16:ℚ), (5/16:ℚ)⟩ : RatInterval).Contains v58 := by simpa [v58,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5/16:ℚ)
  let v60 : ℝ := v58 ^ v36
  have h60 : (⟨(910732939887/10000000000000:ℚ), (91073293989/1000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/16:ℚ) (910732939887,910732939890)) (right:=powerIntervalFromScaled (5/16:ℚ) (910732939887,910732939890)) h58 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v50 - v60
  have h62 : (⟨(-91073293989/1000000000000:ℚ), (-910732939887/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h60) (by decide +kernel) (by decide +kernel)
  have h62SignedHi : signedNormPower p (-5/16 : ℝ)=v62 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v62,v60,v36,v58,v2,v50]
  have h62Hi : v62≤(-910732939887/10000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h62.2
  have h44Lo : (-1/2 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(-5/16 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v70 : ℝ := signedNormPower p v44
  have h70 : (⟨(-479632059663/2000000000000:ℚ), (-910732939887/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := by
    have hl := h52Lo.trans_eq h52SignedLo.symm
    have hu := h62SignedHi.trans_le h62Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v72 : ℝ := v4 * v70
  have h72 : (⟨(-479632059663/1000000000000:ℚ), (-910732939887/5000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v28 ^ v36
  have h74 : (⟨(41890013586883/10000000000000:ℚ), (42502108890837/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (10022253726481/5000000000000:ℚ) (41890013586883,41890013586886)) (right:=powerIntervalFromScaled (4037231252971/2000000000000:ℚ) (42502108890834,42502108890837)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v72 / v74
  have h76 : (⟨(-1144979479819/10000000000000:ℚ), (-428558941499/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h72 h74 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v34 * v42
  have h78 : (⟨(835975799529/5000000000000:ℚ), (3421453986679/10000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v0 * v76
  have h80 : (⟨(-637679146593/5000000000000:ℚ), (-477358948167/10000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h76) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(85972421889/400000000000:ℚ), (939362455973/2000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 / v6
  have h84 : (⟨(4773102095799/10000000000000:ℚ), (4773102095801/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v82 - v84
  have h86 : (⟨(-81993485893/312500000000:ℚ), (-38144907967/5000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h82 h84) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v58,v60,v62,v70,v72,v74,v76,v78,v80,v82,v84,v86,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h86

private theorem cyclicDeficitBound0 (t : ℝ) (htI : (⟨(11/16:ℚ), (11/16:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(4823656971/500000000000:ℚ), (48236569717/5000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (153/50 : ℝ) (111387/100000 : ℝ) t) := by
  let p : ℝ := (153/50 : ℝ)
  have hpI : (⟨(153/50:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(153/50 : ℝ) := by norm_num
  let v0 : ℝ := (111387/100000 : ℝ)
  have h0 : (⟨(111387/100000:ℚ), (111387/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (111387/100000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(50/153:ℚ), (50/153:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(5/16:ℚ), (5/16:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(5/16:ℚ), (5/16:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(3177272542423/10000000000000:ℚ), (1588636271213/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11/16:ℚ) (3177272542423,3177272542426)) (right:=powerIntervalFromScaled (11/16:ℚ) (3177272542423,3177272542426)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(23177272542423/10000000000000:ℚ), (11588636271213/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(3290344892917/2500000000000:ℚ), (1645172446459/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (23177272542423/10000000000000:ℚ) (13161379571668,13161379571671)) (right:=powerIntervalFromScaled (11588636271213/5000000000000:ℚ) (13161379571669,13161379571672)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(142302021857/5000000000000:ℚ), (284604043717/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/16:ℚ) (284604043714,284604043717)) (right:=powerIntervalFromScaled (5/16:ℚ) (284604043714,284604043717)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(142302021857/2500000000000:ℚ), (284604043717/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(10424657608411/1250000000000:ℚ), (83397260867291/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) (right:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(20991617238679/2500000000000:ℚ), (3358658758189/400000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(10022253726481/5000000000000:ℚ), (10022253726483/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (20991617238679/2500000000000:ℚ) (20044507452962,20044507452965)) (right:=powerIntervalFromScaled (3358658758189/400000000000:ℚ) (20044507452963,20044507452966)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(14319306287399/10000000000000:ℚ), (7159653143701/5000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) (right:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(111387/50000:ℚ), (111387/50000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(61387/50000:ℚ), (61387/50000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(16158752155319/10000000000000:ℚ), (646350086213/400000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(2232697551663/1000000000000:ℚ), (5581743879159/2500000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-6168223361317/10000000000000:ℚ), (-1233644672261/2000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(21/16:ℚ), (21/16:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(18794089502211/10000000000000:ℚ), (2349261187777/1250000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(6264696500737/10000000000000:ℚ), (6264696500739/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(4823656971/500000000000:ℚ), (48236569717/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip0 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (1/2 : ℝ)≤t) (hhi : t≤(11/16 : ℝ)) : cyclicRatio (153/50 : ℝ) t≤(111387/100000 : ℝ) := by
  have hp : 1<(153/50 : ℝ) := by norm_num
  have hi : t∈Set.Icc (1/2 : ℝ) (11/16 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound0 (11/16 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (4823656971/500000000000 : ℝ)≤cyclicLineDeficit (153/50 : ℝ) (111387/100000 : ℝ) (11/16 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_right hp (by norm_num : 0<(1/2 : ℝ)) hi
  · intro u hu
    have bound := cyclicSlopeBound0 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have sign : cyclicLineSlope (153/50 : ℝ) (111387/100000 : ℝ) u≤(-38144907967/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.2
    linarith only [sign]
  · linarith only [value]

private theorem cyclicSlopeBound1 (t : ℝ) (htI : (⟨(11/16:ℚ), (25/32:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(-290750039149/2000000000000:ℚ), (-94602258127/10000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (153/50 : ℝ) (111387/100000 : ℝ) t) := by
  let p : ℝ := (153/50 : ℝ)
  have hpI : (⟨(153/50:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(153/50 : ℝ) := by norm_num
  let v0 : ℝ := (111387/100000 : ℝ)
  have h0 : (⟨(111387/100000:ℚ), (111387/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (111387/100000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(50/153:ℚ), (50/153:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(7/32:ℚ), (5/16:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(7/32:ℚ), (5/16:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(3177272542423/10000000000000:ℚ), (4698264825677/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11/16:ℚ) (3177272542423,3177272542426)) (right:=powerIntervalFromScaled (25/32:ℚ) (4698264825674,4698264825677)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(23177272542423/10000000000000:ℚ), (24698264825677/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(3290344892917/2500000000000:ℚ), (1343762035287/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (23177272542423/10000000000000:ℚ) (13161379571668,13161379571671)) (right:=powerIntervalFromScaled (24698264825677/10000000000000:ℚ) (13437620352867,13437620352870)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(95552283177/10000000000000:ℚ), (284604043717/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7/32:ℚ) (95552283177,95552283180)) (right:=powerIntervalFromScaled (5/16:ℚ) (284604043714,284604043717)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(95552283177/5000000000000:ℚ), (284604043717/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(10424657608411/1250000000000:ℚ), (83397260867291/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) (right:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(41794182716821/5000000000000:ℚ), (3358658758189/400000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(4002993113327/2000000000000:ℚ), (10022253726483/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41794182716821/5000000000000:ℚ) (20014965566635,20014965566638)) (right:=powerIntervalFromScaled (3358658758189/400000000000:ℚ) (20044507452963,20044507452966)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(14319306287399/10000000000000:ℚ), (7159653143701/5000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) (right:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(111387/50000:ℚ), (111387/50000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(61387/50000:ℚ), (61387/50000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(103/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(924297466887/2000000000000:ℚ), (3006889488433/5000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11/16:ℚ) (4621487334435,4621487334438)) (right:=powerIntervalFromScaled (25/32:ℚ) (6013778976863,6013778976866)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(17610063151969/10000000000000:ℚ), (4594984859133/2500000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3290344892917/2500000000000:ℚ) (17610063151969,17610063151972)) (right:=powerIntervalFromScaled (1343762035287/1000000000000:ℚ) (18379939436529,18379939436532)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(2514419239733/10000000000000:ℚ), (1707483648687/5000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(-5/16:ℚ), (-7/32:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (5/16 : ℝ)
  have h46 : (⟨(5/16:ℚ), (5/16:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5/16:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(910732939887/10000000000000:ℚ), (91073293989/1000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/16:ℚ) (910732939887,910732939890)) (right:=powerIntervalFromScaled (5/16:ℚ) (910732939887,910732939890)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v52 : ℝ := v50 - v48
  have h52 : (⟨(-91073293989/1000000000000:ℚ), (-910732939887/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h48) (by decide +kernel) (by decide +kernel)
  have h52SignedLo : signedNormPower p (-5/16 : ℝ)=v52 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v52,v48,v36,v46,v2,v50]
  have h52Lo : (-91073293989/1000000000000 : ℝ)≤v52 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h52.1
  let v58 : ℝ := (7/32 : ℝ)
  have h58 : (⟨(7/32:ℚ), (7/32:ℚ)⟩ : RatInterval).Contains v58 := by simpa [v58,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (7/32:ℚ)
  let v60 : ℝ := v58 ^ v36
  have h60 : (⟨(218405218693/5000000000000:ℚ), (436810437389/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7/32:ℚ) (436810437386,436810437389)) (right:=powerIntervalFromScaled (7/32:ℚ) (436810437386,436810437389)) h58 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v50 - v60
  have h62 : (⟨(-436810437389/10000000000000:ℚ), (-218405218693/5000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h60) (by decide +kernel) (by decide +kernel)
  have h62SignedHi : signedNormPower p (-7/32 : ℝ)=v62 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v62,v60,v36,v58,v2,v50]
  have h62Hi : v62≤(-218405218693/5000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h62.2
  have h44Lo : (-5/16 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(-7/32 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v70 : ℝ := signedNormPower p v44
  have h70 : (⟨(-91073293989/1000000000000:ℚ), (-218405218693/5000000000000:ℚ)⟩ : RatInterval).Contains v70 := by
    have hl := h52Lo.trans_eq h52SignedLo.symm
    have hu := h62SignedHi.trans_le h62Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v72 : ℝ := v4 * v70
  have h72 : (⟨(-91073293989/500000000000:ℚ), (-218405218693/2500000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v28 ^ v36
  have h74 : (⟨(41762932419411/10000000000000:ℚ), (41890013586903/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4002993113327/2000000000000:ℚ) (41762932419411,41762932419414)) (right:=powerIntervalFromScaled (10022253726483/5000000000000:ℚ) (41890013586900,41890013586903)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v72 / v74
  have h76 : (⟨(-218072076631/5000000000000:ℚ), (-52137777/2500000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h72 h74 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v34 * v42
  have h78 : (⟨(3087053077389/10000000000000:ℚ), (2096345974839/5000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v0 * v76
  have h80 : (⟨(-242903943997/5000000000000:ℚ), (-232298822667/10000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h76) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(414918987507/1250000000000:ℚ), (584812479709/1250000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 / v6
  have h84 : (⟨(4773102095799/10000000000000:ℚ), (4773102095801/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v82 - v84
  have h86 : (⟨(-290750039149/2000000000000:ℚ), (-94602258127/10000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h82 h84) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v58,v60,v62,v70,v72,v74,v76,v78,v80,v82,v84,v86,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h86

private theorem cyclicDeficitBound1 (t : ℝ) (htI : (⟨(25/32:ℚ), (25/32:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(2105249557/1000000000000:ℚ), (657890487/312500000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (153/50 : ℝ) (111387/100000 : ℝ) t) := by
  let p : ℝ := (153/50 : ℝ)
  have hpI : (⟨(153/50:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(153/50 : ℝ) := by norm_num
  let v0 : ℝ := (111387/100000 : ℝ)
  have h0 : (⟨(111387/100000:ℚ), (111387/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (111387/100000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(50/153:ℚ), (50/153:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(7/32:ℚ), (7/32:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(7/32:ℚ), (7/32:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(2349132412837/5000000000000:ℚ), (4698264825677/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25/32:ℚ) (4698264825674,4698264825677)) (right:=powerIntervalFromScaled (25/32:ℚ) (4698264825674,4698264825677)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(12349132412837/5000000000000:ℚ), (24698264825677/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(13437620352867/10000000000000:ℚ), (1343762035287/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12349132412837/5000000000000:ℚ) (13437620352867,13437620352870)) (right:=powerIntervalFromScaled (24698264825677/10000000000000:ℚ) (13437620352867,13437620352870)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(95552283177/10000000000000:ℚ), (4777614159/500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7/32:ℚ) (95552283177,95552283180)) (right:=powerIntervalFromScaled (7/32:ℚ) (95552283177,95552283180)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(95552283177/5000000000000:ℚ), (4777614159/250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(10424657608411/1250000000000:ℚ), (83397260867291/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) (right:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(41794182716821/5000000000000:ℚ), (83588365433651/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(4002993113327/2000000000000:ℚ), (20014965566639/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41794182716821/5000000000000:ℚ) (20014965566635,20014965566638)) (right:=powerIntervalFromScaled (83588365433651/10000000000000:ℚ) (20014965566636,20014965566639)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(14319306287399/10000000000000:ℚ), (7159653143701/5000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) (right:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(111387/50000:ℚ), (111387/50000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(61387/50000:ℚ), (61387/50000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(4124476003007/2500000000000:ℚ), (16497904012033/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(22294069695707/10000000000000:ℚ), (22294069695713/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-1159233136737/2000000000000:ℚ), (-2898082841837/5000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(39/32:ℚ), (39/32:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(17451654537767/10000000000000:ℚ), (4362913634443/2500000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(1163443635851/2000000000000:ℚ), (2908609089629/5000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(2105249557/1000000000000:ℚ), (657890487/312500000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip1 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (11/16 : ℝ)≤t) (hhi : t≤(25/32 : ℝ)) : cyclicRatio (153/50 : ℝ) t≤(111387/100000 : ℝ) := by
  have hp : 1<(153/50 : ℝ) := by norm_num
  have hi : t∈Set.Icc (11/16 : ℝ) (25/32 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound1 (25/32 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (2105249557/1000000000000 : ℝ)≤cyclicLineDeficit (153/50 : ℝ) (111387/100000 : ℝ) (25/32 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_right hp (by norm_num : 0<(11/16 : ℝ)) hi
  · intro u hu
    have bound := cyclicSlopeBound1 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have sign : cyclicLineSlope (153/50 : ℝ) (111387/100000 : ℝ) u≤(-94602258127/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.2
    linarith only [sign]
  · linarith only [value]

private theorem cyclicSlopeBound2 (t : ℝ) (htI : (⟨(25/32:ℚ), (53/64:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(-177910138209/2500000000000:ℚ), (-2629352149/2500000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (153/50 : ℝ) (111387/100000 : ℝ) t) := by
  let p : ℝ := (153/50 : ℝ)
  have hpI : (⟨(153/50:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(153/50 : ℝ) := by norm_num
  let v0 : ℝ := (111387/100000 : ℝ)
  have h0 : (⟨(111387/100000:ℚ), (111387/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (111387/100000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(50/153:ℚ), (50/153:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(11/64:ℚ), (7/32:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(11/64:ℚ), (7/32:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(2349132412837/5000000000000:ℚ), (701913270913/1250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25/32:ℚ) (4698264825674,4698264825677)) (right:=powerIntervalFromScaled (53/64:ℚ) (5615306167301,5615306167304)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(12349132412837/5000000000000:ℚ), (3201913270913/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(13437620352867/10000000000000:ℚ), (13598674712373/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12349132412837/5000000000000:ℚ) (13437620352867,13437620352870)) (right:=powerIntervalFromScaled (3201913270913/1250000000000:ℚ) (13598674712370,13598674712373)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(45682608689/10000000000000:ℚ), (4777614159/500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11/64:ℚ) (45682608689,45682608692)) (right:=powerIntervalFromScaled (7/32:ℚ) (95552283177,95552283180)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(45682608689/5000000000000:ℚ), (4777614159/250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(10424657608411/1250000000000:ℚ), (83397260867291/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) (right:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(41744313042333/5000000000000:ℚ), (83588365433651/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20007157767569/10000000000000:ℚ), (20014965566639/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41744313042333/5000000000000:ℚ) (20007157767569,20007157767572)) (right:=powerIntervalFromScaled (83588365433651/10000000000000:ℚ) (20014965566636,20014965566639)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(14319306287399/10000000000000:ℚ), (7159653143701/5000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) (right:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(111387/50000:ℚ), (111387/50000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(61387/50000:ℚ), (61387/50000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(103/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(6013778976863/10000000000000:ℚ), (13243646621/19531250000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25/32:ℚ) (6013778976863,6013778976866)) (right:=powerIntervalFromScaled (53/64:ℚ) (6780747069949,6780747069952)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(459498485913/250000000000:ℚ), (1883661953029/1000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13437620352867/10000000000000:ℚ) (18379939436520,18379939436523)) (right:=powerIntervalFromScaled (13598674712373/10000000000000:ℚ) (18836619530287,18836619530290)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(1596299953713/5000000000000:ℚ), (737842155941/2000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(-7/32:ℚ), (-11/64:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (7/32 : ℝ)
  have h46 : (⟨(7/32:ℚ), (7/32:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (7/32:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(218405218693/5000000000000:ℚ), (436810437389/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7/32:ℚ) (436810437386,436810437389)) (right:=powerIntervalFromScaled (7/32:ℚ) (436810437386,436810437389)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v52 : ℝ := v50 - v48
  have h52 : (⟨(-436810437389/10000000000000:ℚ), (-218405218693/5000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h48) (by decide +kernel) (by decide +kernel)
  have h52SignedLo : signedNormPower p (-7/32 : ℝ)=v52 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v52,v48,v36,v46,v2,v50]
  have h52Lo : (-436810437389/10000000000000 : ℝ)≤v52 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h52.1
  let v58 : ℝ := (11/64 : ℝ)
  have h58 : (⟨(11/64:ℚ), (11/64:ℚ)⟩ : RatInterval).Contains v58 := by simpa [v58,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11/64:ℚ)
  let v60 : ℝ := v58 ^ v36
  have h60 : (⟨(26578972329/1000000000000:ℚ), (265789723293/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11/64:ℚ) (265789723290,265789723293)) (right:=powerIntervalFromScaled (11/64:ℚ) (265789723290,265789723293)) h58 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v50 - v60
  have h62 : (⟨(-265789723293/10000000000000:ℚ), (-26578972329/1000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h60) (by decide +kernel) (by decide +kernel)
  have h62SignedHi : signedNormPower p (-11/64 : ℝ)=v62 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v62,v60,v36,v58,v2,v50]
  have h62Hi : v62≤(-26578972329/1000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h62.2
  have h44Lo : (-7/32 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(-11/64 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v70 : ℝ := signedNormPower p v44
  have h70 : (⟨(-436810437389/10000000000000:ℚ), (-26578972329/1000000000000:ℚ)⟩ : RatInterval).Contains v70 := by
    have hl := h52Lo.trans_eq h52SignedLo.symm
    have hu := h62SignedHi.trans_le h62Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v72 : ℝ := v4 * v70
  have h72 : (⟨(-436810437389/5000000000000:ℚ), (-26578972329/500000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v28 ^ v36
  have h74 : (⟨(41729378582687/10000000000000:ℚ), (41762932419431/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (20007157767569/10000000000000:ℚ) (41729378582687,41729378582690)) (right:=powerIntervalFromScaled (20014965566639/10000000000000:ℚ) (41762932419428,41762932419431)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v72 / v74
  have h76 : (⟨(-41870782861/2000000000000:ℚ), (-15910623841/1250000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h72 h74 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v34 * v42
  have h78 : (⟨(3919682610343/10000000000000:ℚ), (1132347910669/2500000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v0 * v76
  have h80 : (⟨(-233193044527/10000000000000:ℚ), (-70889466311/5000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h76) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(812292308593/2000000000000:ℚ), (4762584687203/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 / v6
  have h84 : (⟨(4773102095799/10000000000000:ℚ), (4773102095801/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v82 - v84
  have h86 : (⟨(-177910138209/2500000000000:ℚ), (-2629352149/2500000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h82 h84) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v58,v60,v62,v70,v72,v74,v76,v78,v80,v82,v84,v86,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h86

private theorem cyclicDeficitBound2 (t : ℝ) (htI : (⟨(53/64:ℚ), (53/64:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(3743087313/10000000000000:ℚ), (935771831/2500000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (153/50 : ℝ) (111387/100000 : ℝ) t) := by
  let p : ℝ := (153/50 : ℝ)
  have hpI : (⟨(153/50:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(153/50 : ℝ) := by norm_num
  let v0 : ℝ := (111387/100000 : ℝ)
  have h0 : (⟨(111387/100000:ℚ), (111387/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (111387/100000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(50/153:ℚ), (50/153:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(11/64:ℚ), (11/64:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(11/64:ℚ), (11/64:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(5615306167301/10000000000000:ℚ), (701913270913/1250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (53/64:ℚ) (5615306167301,5615306167304)) (right:=powerIntervalFromScaled (53/64:ℚ) (5615306167301,5615306167304)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(25615306167301/10000000000000:ℚ), (3201913270913/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(1359867471237/1000000000000:ℚ), (13598674712373/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25615306167301/10000000000000:ℚ) (13598674712370,13598674712373)) (right:=powerIntervalFromScaled (3201913270913/1250000000000:ℚ) (13598674712370,13598674712373)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(45682608689/10000000000000:ℚ), (11420652173/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11/64:ℚ) (45682608689,45682608692)) (right:=powerIntervalFromScaled (11/64:ℚ) (45682608689,45682608692)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(45682608689/5000000000000:ℚ), (11420652173/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(10424657608411/1250000000000:ℚ), (83397260867291/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) (right:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(41744313042333/5000000000000:ℚ), (3339545043387/400000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20007157767569/10000000000000:ℚ), (20007157767573/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41744313042333/5000000000000:ℚ) (20007157767569,20007157767572)) (right:=powerIntervalFromScaled (3339545043387/400000000000:ℚ) (20007157767570,20007157767573)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(14319306287399/10000000000000:ℚ), (7159653143701/5000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) (right:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(111387/50000:ℚ), (111387/50000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(61387/50000:ℚ), (61387/50000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(3339127378273/2000000000000:ℚ), (16695636891369/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(11142686411281/5000000000000:ℚ), (22285372822567/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-2794867965601/5000000000000:ℚ), (-5589735931193/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(75/64:ℚ), (75/64:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(3356087411109/2000000000000:ℚ), (335608741111/200000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(1118695803703/2000000000000:ℚ), (5593479018517/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(3743087313/10000000000000:ℚ), (935771831/2500000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip2 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (25/32 : ℝ)≤t) (hhi : t≤(53/64 : ℝ)) : cyclicRatio (153/50 : ℝ) t≤(111387/100000 : ℝ) := by
  have hp : 1<(153/50 : ℝ) := by norm_num
  have hi : t∈Set.Icc (25/32 : ℝ) (53/64 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound2 (53/64 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (3743087313/10000000000000 : ℝ)≤cyclicLineDeficit (153/50 : ℝ) (111387/100000 : ℝ) (53/64 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_right hp (by norm_num : 0<(25/32 : ℝ)) hi
  · intro u hu
    have bound := cyclicSlopeBound2 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have sign : cyclicLineSlope (153/50 : ℝ) (111387/100000 : ℝ) u≤(-2629352149/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.2
    linarith only [sign]
  · linarith only [value]

private theorem cyclicSlopeBound3 (t : ℝ) (htI : (⟨(53/64:ℚ), (215/256:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(-16204199369/625000000000:ℚ), (-81807538487/10000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (153/50 : ℝ) (111387/100000 : ℝ) t) := by
  let p : ℝ := (153/50 : ℝ)
  have hpI : (⟨(153/50:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(153/50 : ℝ) := by norm_num
  let v0 : ℝ := (111387/100000 : ℝ)
  have h0 : (⟨(111387/100000:ℚ), (111387/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (111387/100000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(50/153:ℚ), (50/153:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(41/256:ℚ), (11/64:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(41/256:ℚ), (11/64:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(5615306167301/10000000000000:ℚ), (5862021318191/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (53/64:ℚ) (5615306167301,5615306167304)) (right:=powerIntervalFromScaled (215/256:ℚ) (5862021318188,5862021318191)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(25615306167301/10000000000000:ℚ), (25862021318191/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(1359867471237/1000000000000:ℚ), (1705167426603/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25615306167301/10000000000000:ℚ) (13598674712370,13598674712373)) (right:=powerIntervalFromScaled (25862021318191/10000000000000:ℚ) (13641339412821,13641339412824)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(9201196729/2500000000000:ℚ), (11420652173/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/256:ℚ) (36804786916,36804786919)) (right:=powerIntervalFromScaled (11/64:ℚ) (45682608689,45682608692)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(9201196729/1250000000000:ℚ), (11420652173/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(10424657608411/1250000000000:ℚ), (83397260867291/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) (right:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(521692940257/62500000000:ℚ), (3339545043387/400000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(5001441790339/2500000000000:ℚ), (20007157767573/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (521692940257/62500000000:ℚ) (20005767161356,20005767161359)) (right:=powerIntervalFromScaled (3339545043387/400000000000:ℚ) (20007157767570,20007157767573)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(14319306287399/10000000000000:ℚ), (7159653143701/5000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) (right:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(111387/50000:ℚ), (111387/50000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(61387/50000:ℚ), (61387/50000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(103/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(6780747069949/10000000000000:ℚ), (3489947575481/5000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (53/64:ℚ) (6780747069949,6780747069952)) (right:=powerIntervalFromScaled (215/256:ℚ) (6979895150959,6979895150962)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(9418309765139/5000000000000:ℚ), (592455140757/312500000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1359867471237/1000000000000:ℚ) (18836619530278,18836619530281)) (right:=powerIntervalFromScaled (1705167426603/1250000000000:ℚ) (18958564504221,18958564504224)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(357661418323/1000000000000:ℚ), (231593278313/625000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(-11/64:ℚ), (-41/256:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (11/64 : ℝ)
  have h46 : (⟨(11/64:ℚ), (11/64:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11/64:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(26578972329/1000000000000:ℚ), (265789723293/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11/64:ℚ) (265789723290,265789723293)) (right:=powerIntervalFromScaled (11/64:ℚ) (265789723290,265789723293)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v52 : ℝ := v50 - v48
  have h52 : (⟨(-265789723293/10000000000000:ℚ), (-26578972329/1000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h48) (by decide +kernel) (by decide +kernel)
  have h52SignedLo : signedNormPower p (-11/64 : ℝ)=v52 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v52,v48,v36,v46,v2,v50]
  have h52Lo : (-265789723293/10000000000000 : ℝ)≤v52 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h52.1
  let v58 : ℝ := (41/256 : ℝ)
  have h58 : (⟨(41/256:ℚ), (41/256:ℚ)⟩ : RatInterval).Contains v58 := by simpa [v58,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/256:ℚ)
  let v60 : ℝ := v58 ^ v36
  have h60 : (⟨(114902749399/5000000000000:ℚ), (229805498801/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/256:ℚ) (229805498798,229805498801)) (right:=powerIntervalFromScaled (41/256:ℚ) (229805498798,229805498801)) h58 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v50 - v60
  have h62 : (⟨(-229805498801/10000000000000:ℚ), (-114902749399/5000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h60) (by decide +kernel) (by decide +kernel)
  have h62SignedHi : signedNormPower p (-41/256 : ℝ)=v62 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v62,v60,v36,v58,v2,v50]
  have h62Hi : v62≤(-114902749399/5000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h62.2
  have h44Lo : (-11/64 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(-41/256 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v70 : ℝ := signedNormPower p v44
  have h70 : (⟨(-265789723293/10000000000000:ℚ), (-114902749399/5000000000000:ℚ)⟩ : RatInterval).Contains v70 := by
    have hl := h52Lo.trans_eq h52SignedLo.symm
    have hu := h62SignedHi.trans_le h62Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v72 : ℝ := v4 * v70
  have h72 : (⟨(-265789723293/5000000000000:ℚ), (-114902749399/2500000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v28 ^ v36
  have h74 : (⟨(4172340394041/1000000000000:ℚ), (41729378582707/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5001441790339/2500000000000:ℚ) (41723403940410,41723403940413)) (right:=powerIntervalFromScaled (20007157767573/10000000000000:ℚ) (41729378582704,41729378582707)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v72 / v74
  have h76 : (⟨(-25481115939/2000000000000:ℚ), (-55070433973/5000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h72 h74 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v34 * v42
  have h78 : (⟨(2195576148659/5000000000000:ℚ), (4549381304257/10000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v0 * v76
  have h80 : (⟨(-28382650611/2000000000000:ℚ), (-122682608579/10000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h76) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(4513834905897/10000000000000:ℚ), (36650738729/78125000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 / v6
  have h84 : (⟨(4773102095799/10000000000000:ℚ), (4773102095801/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v82 - v84
  have h86 : (⟨(-16204199369/625000000000:ℚ), (-81807538487/10000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h82 h84) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v58,v60,v62,v70,v72,v74,v76,v78,v80,v82,v84,v86,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h86

private theorem cyclicDeficitBound3 (t : ℝ) (htI : (⟨(215/256:ℚ), (215/256:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(869205501/5000000000000:ℚ), (869205507/5000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (153/50 : ℝ) (111387/100000 : ℝ) t) := by
  let p : ℝ := (153/50 : ℝ)
  have hpI : (⟨(153/50:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(153/50 : ℝ) := by norm_num
  let v0 : ℝ := (111387/100000 : ℝ)
  have h0 : (⟨(111387/100000:ℚ), (111387/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (111387/100000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(50/153:ℚ), (50/153:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(41/256:ℚ), (41/256:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(41/256:ℚ), (41/256:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(1465505329547/2500000000000:ℚ), (5862021318191/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (215/256:ℚ) (5862021318188,5862021318191)) (right:=powerIntervalFromScaled (215/256:ℚ) (5862021318188,5862021318191)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(6465505329547/2500000000000:ℚ), (25862021318191/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(682066970641/500000000000:ℚ), (1705167426603/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6465505329547/2500000000000:ℚ) (13641339412820,13641339412823)) (right:=powerIntervalFromScaled (25862021318191/10000000000000:ℚ) (13641339412821,13641339412824)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(9201196729/2500000000000:ℚ), (36804786919/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/256:ℚ) (36804786916,36804786919)) (right:=powerIntervalFromScaled (41/256:ℚ) (36804786916,36804786919)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(9201196729/1250000000000:ℚ), (36804786919/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(10424657608411/1250000000000:ℚ), (83397260867291/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) (right:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(521692940257/62500000000:ℚ), (83470870441129/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(5001441790339/2500000000000:ℚ), (20005767161359/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (521692940257/62500000000:ℚ) (20005767161356,20005767161359)) (right:=powerIntervalFromScaled (83470870441129/10000000000000:ℚ) (20005767161356,20005767161359)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(14319306287399/10000000000000:ℚ), (7159653143701/5000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) (right:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(111387/50000:ℚ), (111387/50000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(61387/50000:ℚ), (61387/50000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(3349603610139/2000000000000:ℚ), (16748018050701/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(22283823868019/10000000000000:ℚ), (22283823868023/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-345987863583/625000000000:ℚ), (-2767902908659/5000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(297/256:ℚ), (297/256:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(1661263268499/1000000000000:ℚ), (8306316342497/5000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(553754422833/1000000000000:ℚ), (1384386057083/2500000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(869205501/5000000000000:ℚ), (869205507/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip3 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (53/64 : ℝ)≤t) (hhi : t≤(215/256 : ℝ)) : cyclicRatio (153/50 : ℝ) t≤(111387/100000 : ℝ) := by
  have hp : 1<(153/50 : ℝ) := by norm_num
  have hi : t∈Set.Icc (53/64 : ℝ) (215/256 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound3 (215/256 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (869205501/5000000000000 : ℝ)≤cyclicLineDeficit (153/50 : ℝ) (111387/100000 : ℝ) (215/256 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_right hp (by norm_num : 0<(53/64 : ℝ)) hi
  · intro u hu
    have bound := cyclicSlopeBound3 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have sign : cyclicLineSlope (153/50 : ℝ) (111387/100000 : ℝ) u≤(-81807538487/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.2
    linarith only [sign]
  · linarith only [value]

private theorem cyclicSlopeBound4 (t : ℝ) (htI : (⟨(215/256:ℚ), (109/128:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(-177693763681/10000000000000:ℚ), (620302973/10000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (153/50 : ℝ) (111387/100000 : ℝ) t) := by
  let p : ℝ := (153/50 : ℝ)
  have hpI : (⟨(153/50:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(153/50 : ℝ) := by norm_num
  let v0 : ℝ := (111387/100000 : ℝ)
  have h0 : (⟨(111387/100000:ℚ), (111387/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (111387/100000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(50/153:ℚ), (50/153:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(19/128:ℚ), (41/256:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(19/128:ℚ), (41/256:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(1465505329547/2500000000000:ℚ), (1528982748321/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (215/256:ℚ) (5862021318188,5862021318191)) (right:=powerIntervalFromScaled (109/128:ℚ) (6115930993281,6115930993284)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(6465505329547/2500000000000:ℚ), (6528982748321/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(682066970641/500000000000:ℚ), (6842481562273/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6465505329547/2500000000000:ℚ) (13641339412820,13641339412823)) (right:=powerIntervalFromScaled (6528982748321/2500000000000:ℚ) (13684963124543,13684963124546)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(29169132401/10000000000000:ℚ), (36804786919/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (19/128:ℚ) (29169132401,29169132404)) (right:=powerIntervalFromScaled (41/256:ℚ) (36804786916,36804786919)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(29169132401/5000000000000:ℚ), (36804786919/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(10424657608411/1250000000000:ℚ), (83397260867291/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) (right:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(8345559913209/1000000000000:ℚ), (83470870441129/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(2500571370839/1250000000000:ℚ), (20005767161359/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8345559913209/1000000000000:ℚ) (20004570966712,20004570966715)) (right:=powerIntervalFromScaled (83470870441129/10000000000000:ℚ) (20005767161356,20005767161359)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(14319306287399/10000000000000:ℚ), (7159653143701/5000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) (right:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(111387/50000:ℚ), (111387/50000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(61387/50000:ℚ), (61387/50000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(103/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(6979895150959/10000000000000:ℚ), (7182010707709/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (215/256:ℚ) (6979895150959,6979895150962)) (right:=powerIntervalFromScaled (109/128:ℚ) (7182010707706,7182010707709)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(1895856450421/1000000000000:ℚ), (1908366924749/1000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (682066970641/500000000000:ℚ) (18958564504210,18958564504213)) (right:=powerIntervalFromScaled (6842481562273/5000000000000:ℚ) (19083669247487,19083669247490)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(228595162323/625000000000:ℚ), (473533393451/1250000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(-41/256:ℚ), (-19/128:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (41/256 : ℝ)
  have h46 : (⟨(41/256:ℚ), (41/256:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/256:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(114902749399/5000000000000:ℚ), (229805498801/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/256:ℚ) (229805498798,229805498801)) (right:=powerIntervalFromScaled (41/256:ℚ) (229805498798,229805498801)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v52 : ℝ := v50 - v48
  have h52 : (⟨(-229805498801/10000000000000:ℚ), (-114902749399/5000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h48) (by decide +kernel) (by decide +kernel)
  have h52SignedLo : signedNormPower p (-41/256 : ℝ)=v52 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v52,v48,v36,v46,v2,v50]
  have h52Lo : (-229805498801/10000000000000 : ℝ)≤v52 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h52.1
  let v58 : ℝ := (19/128 : ℝ)
  have h58 : (⟨(19/128:ℚ), (19/128:ℚ)⟩ : RatInterval).Contains v58 := by simpa [v58,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (19/128:ℚ)
  let v60 : ℝ := v58 ^ v36
  have h60 : (⟨(196507839341/10000000000000:ℚ), (12281739959/625000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (19/128:ℚ) (196507839341,196507839344)) (right:=powerIntervalFromScaled (19/128:ℚ) (196507839341,196507839344)) h58 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v50 - v60
  have h62 : (⟨(-12281739959/625000000000:ℚ), (-196507839341/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h60) (by decide +kernel) (by decide +kernel)
  have h62SignedHi : signedNormPower p (-19/128 : ℝ)=v62 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v62,v60,v36,v58,v2,v50]
  have h62Hi : v62≤(-196507839341/10000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h62.2
  have h44Lo : (-41/256 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(-19/128 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v70 : ℝ := signedNormPower p v44
  have h70 : (⟨(-229805498801/10000000000000:ℚ), (-196507839341/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := by
    have hl := h52Lo.trans_eq h52SignedLo.symm
    have hu := h62SignedHi.trans_le h62Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v72 : ℝ := v4 * v70
  have h72 : (⟨(-229805498801/5000000000000:ℚ), (-196507839341/5000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v28 ^ v36
  have h74 : (⟨(5214783115753/1250000000000:ℚ), (20861701970213/5000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2500571370839/1250000000000:ℚ) (41718264926024,41718264926027)) (right:=powerIntervalFromScaled (20005767161359/10000000000000:ℚ) (41723403940423,41723403940426)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v72 / v74
  have h76 : (⟨(-2754255231/250000000000:ℚ), (-47097748693/5000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h72 h74 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v34 * v42
  have h78 : (⟨(4490486793447/10000000000000:ℚ), (930201421561/2000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v0 * v76
  have h80 : (⟨(-122715290967/10000000000000:ℚ), (-104921538673/10000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h76) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(114885208303/250000000000:ℚ), (1193430599693/2500000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 / v6
  have h84 : (⟨(4773102095799/10000000000000:ℚ), (4773102095801/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v82 - v84
  have h86 : (⟨(-177693763681/10000000000000:ℚ), (620302973/10000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h82 h84) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v58,v60,v62,v70,v72,v74,v76,v78,v80,v82,v84,v86,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h86

private theorem cyclicDeficitBound4 (t : ℝ) (htI : (⟨(433/512:ℚ), (433/512:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(547730583/5000000000000:ℚ), (1095461179/10000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (153/50 : ℝ) (111387/100000 : ℝ) t) := by
  let p : ℝ := (153/50 : ℝ)
  have hpI : (⟨(153/50:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(153/50 : ℝ) := by norm_num
  let v0 : ℝ := (111387/100000 : ℝ)
  have h0 : (⟨(111387/100000:ℚ), (111387/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (111387/100000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(50/153:ℚ), (50/153:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(79/512:ℚ), (79/512:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(79/512:ℚ), (79/512:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(1497017547193/2500000000000:ℚ), (239522807551/400000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (433/512:ℚ) (5988070188772,5988070188775)) (right:=powerIntervalFromScaled (433/512:ℚ) (5988070188772,5988070188775)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(6497017547193/2500000000000:ℚ), (1039522807551/400000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(1707878935019/1250000000000:ℚ), (3415757870039/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6497017547193/2500000000000:ℚ) (13663031480152,13663031480155)) (right:=powerIntervalFromScaled (1039522807551/400000000000:ℚ) (13663031480153,13663031480156)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(16418853321/5000000000000:ℚ), (6567541329/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (79/512:ℚ) (32837706642,32837706645)) (right:=powerIntervalFromScaled (79/512:ℚ) (32837706642,32837706645)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(16418853321/2500000000000:ℚ), (6567541329/1000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(10424657608411/1250000000000:ℚ), (83397260867291/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) (right:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(20865734070143/2500000000000:ℚ), (83462936280581/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(10002572850291/5000000000000:ℚ), (10002572850293/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (20865734070143/2500000000000:ℚ) (20005145700582,20005145700585)) (right:=powerIntervalFromScaled (83462936280581/10000000000000:ℚ) (20005145700583,20005145700586)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(14319306287399/10000000000000:ℚ), (7159653143701/5000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) (right:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(111387/50000:ℚ), (111387/50000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(61387/50000:ℚ), (61387/50000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(16774650269441/10000000000000:ℚ), (16774650269447/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(22283131641507/10000000000000:ℚ), (2785391455189/1250000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-5508481372071/10000000000000:ℚ), (-275424068603/500000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(591/512:ℚ), (591/512:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(129130707029/78125000000:ℚ), (4132182624929/2500000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(5509576833237/10000000000000:ℚ), (5509576833239/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(547730583/5000000000000:ℚ), (1095461179/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip4 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (215/256 : ℝ)≤t) (hhi : t≤(109/128 : ℝ)) : cyclicRatio (153/50 : ℝ) t≤(111387/100000 : ℝ) := by
  have hp : 1<(153/50 : ℝ) := by norm_num
  have hi : t∈Set.Icc (215/256 : ℝ) (109/128 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound4 (433/512 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (547730583/5000000000000 : ℝ)≤cyclicLineDeficit (153/50 : ℝ) (111387/100000 : ℝ) (433/512 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_midpoint hp (by norm_num : 0<(215/256 : ℝ)) hi
    (L:=(177693763681/10000000000000 : ℝ)) (by norm_num)
  · intro u hu
    have bound := cyclicSlopeBound4 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have lo : (-177693763681/10000000000000 : ℝ)≤cyclicLineSlope (153/50 : ℝ) (111387/100000 : ℝ) u := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.1
    have hi : cyclicLineSlope (153/50 : ℝ) (111387/100000 : ℝ) u≤(620302973/10000000000000 : ℝ) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.2
    exact abs_le.mpr ⟨by linarith only [lo],by linarith only [hi]⟩
  · rw [show ((215/256 : ℝ)+(109/128 : ℝ))/2=(433/512 : ℝ) by norm_num]
    linarith only [value]

private theorem cyclicSlopeBound5 (t : ℝ) (htI : (⟨(109/128:ℚ), (439/512:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(-71387483697/10000000000000:ℚ), (18086617791/10000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (153/50 : ℝ) (111387/100000 : ℝ) t) := by
  let p : ℝ := (153/50 : ℝ)
  have hpI : (⟨(153/50:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(153/50 : ℝ) := by norm_num
  let v0 : ℝ := (111387/100000 : ℝ)
  have h0 : (⟨(111387/100000:ℚ), (111387/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (111387/100000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(50/153:ℚ), (50/153:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(73/512:ℚ), (19/128:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(73/512:ℚ), (19/128:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(6115930993281/10000000000000:ℚ), (3122808520757/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (109/128:ℚ) (6115930993281,6115930993284)) (right:=powerIntervalFromScaled (439/512:ℚ) (6245617041511,6245617041514)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(26115930993281/10000000000000:ℚ), (13122808520757/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(13684963124543/10000000000000:ℚ), (13707134132139/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26115930993281/10000000000000:ℚ) (13684963124543,13684963124546)) (right:=powerIntervalFromScaled (13122808520757/5000000000000:ℚ) (13707134132136,13707134132139)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(25787062411/10000000000000:ℚ), (7292283101/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (73/512:ℚ) (25787062411,25787062414)) (right:=powerIntervalFromScaled (19/128:ℚ) (29169132401,29169132404)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(25787062411/5000000000000:ℚ), (7292283101/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(10424657608411/1250000000000:ℚ), (83397260867291/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) (right:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(8344883499211/1000000000000:ℚ), (83455599132099/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(4000808217527/2000000000000:ℚ), (4000914193343/2000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8344883499211/1000000000000:ℚ) (20004041087635,20004041087638)) (right:=powerIntervalFromScaled (83455599132099/10000000000000:ℚ) (20004570966712,20004570966715)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(14319306287399/10000000000000:ℚ), (7159653143701/5000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) (right:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(111387/50000:ℚ), (111387/50000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(61387/50000:ℚ), (61387/50000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(103/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(3591005353853/5000000000000:ℚ), (1456836412417/2000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (109/128:ℚ) (7182010707706,7182010707709)) (right:=powerIntervalFromScaled (439/512:ℚ) (7284182062082,7284182062085)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(19083669247479/10000000000000:ℚ), (9573706942863/5000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13684963124543/10000000000000:ℚ) (19083669247479,19083669247482)) (right:=powerIntervalFromScaled (13707134132139/10000000000000:ℚ) (19147413885723,19147413885726)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(750180755539/2000000000000:ℚ), (47712143087/125000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(-19/128:ℚ), (-73/512:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (19/128 : ℝ)
  have h46 : (⟨(19/128:ℚ), (19/128:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (19/128:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(196507839341/10000000000000:ℚ), (12281739959/625000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (19/128:ℚ) (196507839341,196507839344)) (right:=powerIntervalFromScaled (19/128:ℚ) (196507839341,196507839344)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v52 : ℝ := v50 - v48
  have h52 : (⟨(-12281739959/625000000000:ℚ), (-196507839341/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h48) (by decide +kernel) (by decide +kernel)
  have h52SignedLo : signedNormPower p (-19/128 : ℝ)=v52 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v52,v48,v36,v46,v2,v50]
  have h52Lo : (-12281739959/625000000000 : ℝ)≤v52 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h52.1
  let v58 : ℝ := (73/512 : ℝ)
  have h58 : (⟨(73/512:ℚ), (73/512:ℚ)⟩ : RatInterval).Contains v58 := by simpa [v58,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (73/512:ℚ)
  let v60 : ℝ := v58 ^ v36
  have h60 : (⟨(36172536863/2000000000000:ℚ), (90431342159/5000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (73/512:ℚ) (180862684315,180862684318)) (right:=powerIntervalFromScaled (73/512:ℚ) (180862684315,180862684318)) h58 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v50 - v60
  have h62 : (⟨(-90431342159/5000000000000:ℚ), (-36172536863/2000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h60) (by decide +kernel) (by decide +kernel)
  have h62SignedHi : signedNormPower p (-73/512 : ℝ)=v62 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v62,v60,v36,v58,v2,v50]
  have h62Hi : v62≤(-36172536863/2000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h62.2
  have h44Lo : (-19/128 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(-73/512 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v70 : ℝ := signedNormPower p v44
  have h70 : (⟨(-12281739959/625000000000:ℚ), (-36172536863/2000000000000:ℚ)⟩ : RatInterval).Contains v70 := by
    have hl := h52Lo.trans_eq h52SignedLo.symm
    have hu := h62SignedHi.trans_le h62Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v72 : ℝ := v4 * v70
  have h72 : (⟨(-12281739959/312500000000:ℚ), (-36172536863/1000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v28 ^ v36
  have h74 : (⟨(41715988597761/10000000000000:ℚ), (1042956623151/250000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4000808217527/2000000000000:ℚ) (41715988597761,41715988597764)) (right:=powerIntervalFromScaled (4000914193343/2000000000000:ℚ) (41718264926037,41718264926040)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v72 / v74
  have h76 : (⟨(-94212241373/10000000000000:ℚ), (-43353357249/5000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h72 h74 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v34 * v42
  have h78 : (⟨(4605134604027/10000000000000:ℚ), (4686248524291/10000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v0 * v76
  have h80 : (⟨(-104940189299/10000000000000:ℚ), (-96580008077/10000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h76) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(587714326513/1250000000000:ℚ), (479118871359/1000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 / v6
  have h84 : (⟨(4773102095799/10000000000000:ℚ), (4773102095801/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v82 - v84
  have h86 : (⟨(-71387483697/10000000000000:ℚ), (18086617791/10000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h82 h84) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v58,v60,v62,v70,v72,v74,v76,v78,v80,v82,v84,v86,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h86

private theorem cyclicDeficitBound5 (t : ℝ) (htI : (⟨(875/1024:ℚ), (875/1024:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(585527563/10000000000000:ℚ), (585527573/10000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (153/50 : ℝ) (111387/100000 : ℝ) t) := by
  let p : ℝ := (153/50 : ℝ)
  have hpI : (⟨(153/50:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(153/50 : ℝ) := by norm_num
  let v0 : ℝ := (111387/100000 : ℝ)
  have h0 : (⟨(111387/100000:ℚ), (111387/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (111387/100000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(50/153:ℚ), (50/153:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(149/1024:ℚ), (149/1024:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(149/1024:ℚ), (149/1024:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(6180545029853/10000000000000:ℚ), (193142032183/312500000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (875/1024:ℚ) (6180545029853,6180545029856)) (right:=powerIntervalFromScaled (875/1024:ℚ) (6180545029853,6180545029856)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(26180545029853/10000000000000:ℚ), (818142032183/312500000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(13696018722483/10000000000000:ℚ), (6848009361243/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26180545029853/10000000000000:ℚ) (13696018722483,13696018722486)) (right:=powerIntervalFromScaled (818142032183/312500000000:ℚ) (13696018722483,13696018722486)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(27443033389/10000000000000:ℚ), (1715189587/625000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (149/1024:ℚ) (27443033389,27443033392)) (right:=powerIntervalFromScaled (149/1024:ℚ) (27443033389,27443033392)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(27443033389/5000000000000:ℚ), (1715189587/312500000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(10424657608411/1250000000000:ℚ), (83397260867291/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) (right:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(41726073467033/5000000000000:ℚ), (3338085877363/400000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20004300537201/10000000000000:ℚ), (5001075134301/2500000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41726073467033/5000000000000:ℚ) (20004300537201,20004300537204)) (right:=powerIntervalFromScaled (3338085877363/400000000000:ℚ) (20004300537201,20004300537204)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(14319306287399/10000000000000:ℚ), (7159653143701/5000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) (right:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(111387/50000:ℚ), (111387/50000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(61387/50000:ℚ), (61387/50000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(16815150026341/10000000000000:ℚ), (3363030005269/2000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(5570547559843/2500000000000:ℚ), (1392636889961/625000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-1093408042607/2000000000000:ℚ), (-5467040213027/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(1173/1024:ℚ), (1173/1024:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(3280575444359/2000000000000:ℚ), (82014386109/50000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(2733812870299/5000000000000:ℚ), (27338128703/50000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(585527563/10000000000000:ℚ), (585527573/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip5 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (109/128 : ℝ)≤t) (hhi : t≤(439/512 : ℝ)) : cyclicRatio (153/50 : ℝ) t≤(111387/100000 : ℝ) := by
  have hp : 1<(153/50 : ℝ) := by norm_num
  have hi : t∈Set.Icc (109/128 : ℝ) (439/512 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound5 (875/1024 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (585527563/10000000000000 : ℝ)≤cyclicLineDeficit (153/50 : ℝ) (111387/100000 : ℝ) (875/1024 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_midpoint hp (by norm_num : 0<(109/128 : ℝ)) hi
    (L:=(71387483697/10000000000000 : ℝ)) (by norm_num)
  · intro u hu
    have bound := cyclicSlopeBound5 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have lo : (-71387483697/10000000000000 : ℝ)≤cyclicLineSlope (153/50 : ℝ) (111387/100000 : ℝ) u := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.1
    have hi : cyclicLineSlope (153/50 : ℝ) (111387/100000 : ℝ) u≤(18086617791/10000000000000 : ℝ) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.2
    exact abs_le.mpr ⟨by linarith only [lo],by linarith only [hi]⟩
  · rw [show ((109/128 : ℝ)+(439/512 : ℝ))/2=(875/1024 : ℝ) by norm_num]
    linarith only [value]

private theorem cyclicSlopeBound6 (t : ℝ) (htI : (⟨(439/512:ℚ), (221/256:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(-14779732781/5000000000000:ℚ), (60124290261/10000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (153/50 : ℝ) (111387/100000 : ℝ) t) := by
  let p : ℝ := (153/50 : ℝ)
  have hpI : (⟨(153/50:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(153/50 : ℝ) := by norm_num
  let v0 : ℝ := (111387/100000 : ℝ)
  have h0 : (⟨(111387/100000:ℚ), (111387/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (111387/100000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(50/153:ℚ), (50/153:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(35/256:ℚ), (73/512:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(35/256:ℚ), (73/512:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(6245617041511/10000000000000:ℚ), (159428541219/250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (439/512:ℚ) (6245617041511,6245617041514)) (right:=powerIntervalFromScaled (221/256:ℚ) (6377141648757,6377141648760)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(26245617041511/10000000000000:ℚ), (659428541219/250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(1713391766517/1250000000000:ℚ), (13729544259033/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26245617041511/10000000000000:ℚ) (13707134132136,13707134132139)) (right:=powerIntervalFromScaled (659428541219/250000000000:ℚ) (13729544259030,13729544259033)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(708735103/312500000000:ℚ), (12893531207/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (35/256:ℚ) (22679523296,22679523299)) (right:=powerIntervalFromScaled (73/512:ℚ) (25787062411,25787062414)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(708735103/156250000000:ℚ), (12893531207/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(10424657608411/1250000000000:ℚ), (83397260867291/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) (right:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(2086065497847/250000000000:ℚ), (83448834992119/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(10001777097323/5000000000000:ℚ), (10002020543819/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2086065497847/250000000000:ℚ) (20003554194646,20003554194649)) (right:=powerIntervalFromScaled (83448834992119/10000000000000:ℚ) (20004041087635,20004041087638)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(14319306287399/10000000000000:ℚ), (7159653143701/5000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) (right:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(111387/50000:ℚ), (111387/50000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(61387/50000:ℚ), (61387/50000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(103/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(3642091031041/5000000000000:ℚ), (3693548104259/5000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (439/512:ℚ) (7284182062082,7284182062085)) (right:=powerIntervalFromScaled (221/256:ℚ) (7387096208515,7387096208518)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(9573706942857/5000000000000:ℚ), (19211957185989/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1713391766517/1250000000000:ℚ) (19147413885714,19147413885717)) (right:=powerIntervalFromScaled (13729544259033/10000000000000:ℚ) (19211957185986,19211957185989)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(758296720273/2000000000000:ℚ), (964503124627/2500000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(-73/512:ℚ), (-35/256:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (73/512 : ℝ)
  have h46 : (⟨(73/512:ℚ), (73/512:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (73/512:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(36172536863/2000000000000:ℚ), (90431342159/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (73/512:ℚ) (180862684315,180862684318)) (right:=powerIntervalFromScaled (73/512:ℚ) (180862684315,180862684318)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v52 : ℝ := v50 - v48
  have h52 : (⟨(-90431342159/5000000000000:ℚ), (-36172536863/2000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h48) (by decide +kernel) (by decide +kernel)
  have h52SignedLo : signedNormPower p (-73/512 : ℝ)=v52 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v52,v48,v36,v46,v2,v50]
  have h52Lo : (-90431342159/5000000000000 : ℝ)≤v52 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h52.1
  let v58 : ℝ := (35/256 : ℝ)
  have h58 : (⟨(35/256:ℚ), (35/256:ℚ)⟩ : RatInterval).Contains v58 := by simpa [v58,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (35/256:ℚ)
  let v60 : ℝ := v58 ^ v36
  have h60 : (⟨(165884513263/10000000000000:ℚ), (82942256633/5000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (35/256:ℚ) (165884513263,165884513266)) (right:=powerIntervalFromScaled (35/256:ℚ) (165884513263,165884513266)) h58 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v50 - v60
  have h62 : (⟨(-82942256633/5000000000000:ℚ), (-165884513263/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h60) (by decide +kernel) (by decide +kernel)
  have h62SignedHi : signedNormPower p (-35/256 : ℝ)=v62 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v62,v60,v36,v58,v2,v50]
  have h62Hi : v62≤(-165884513263/10000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h62.2
  have h44Lo : (-73/512 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(-35/256 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v70 : ℝ := signedNormPower p v44
  have h70 : (⟨(-90431342159/5000000000000:ℚ), (-165884513263/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := by
    have hl := h52Lo.trans_eq h52SignedLo.symm
    have hu := h62SignedHi.trans_le h62Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v72 : ℝ := v4 * v70
  have h72 : (⟨(-90431342159/2500000000000:ℚ), (-165884513263/5000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v28 ^ v36
  have h74 : (⟨(20856948495731/5000000000000:ℚ), (41715988597777/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (10001777097323/5000000000000:ℚ) (41713896991462,41713896991465)) (right:=powerIntervalFromScaled (10002020543819/5000000000000:ℚ) (41715988597774,41715988597777)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v72 / v74
  have h76 : (⟨(-86715793711/10000000000000:ℚ), (-79530424107/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h72 h74 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v34 * v42
  have h78 : (⟨(4654956076739/10000000000000:ℚ), (4736636264919/10000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v0 * v76
  have h80 : (⟨(-96590121141/10000000000000:ℚ), (-177173107/20000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h76) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(4743542630239/10000000000000:ℚ), (241661319303/500000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 / v6
  have h84 : (⟨(4773102095799/10000000000000:ℚ), (4773102095801/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v82 - v84
  have h86 : (⟨(-14779732781/5000000000000:ℚ), (60124290261/10000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h82 h84) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v58,v60,v62,v70,v72,v74,v76,v78,v80,v82,v84,v86,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h86

private theorem cyclicDeficitBound6 (t : ℝ) (htI : (⟨(881/1024:ℚ), (881/1024:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(551209229/10000000000000:ℚ), (551209241/10000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (153/50 : ℝ) (111387/100000 : ℝ) t) := by
  let p : ℝ := (153/50 : ℝ)
  have hpI : (⟨(153/50:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(153/50 : ℝ) := by norm_num
  let v0 : ℝ := (111387/100000 : ℝ)
  have h0 : (⟨(111387/100000:ℚ), (111387/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (111387/100000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(50/153:ℚ), (50/153:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(143/1024:ℚ), (143/1024:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(143/1024:ℚ), (143/1024:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(3155574346419/5000000000000:ℚ), (6311148692841/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (881/1024:ℚ) (6311148692838,6311148692841)) (right:=powerIntervalFromScaled (881/1024:ℚ) (6311148692838,6311148692841)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(13155574346419/5000000000000:ℚ), (26311148692841/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(6859154661039/5000000000000:ℚ), (13718309322081/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13155574346419/5000000000000:ℚ) (13718309322078,13718309322081)) (right:=powerIntervalFromScaled (26311148692841/10000000000000:ℚ) (13718309322078,13718309322081)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(24199723691/10000000000000:ℚ), (12099861847/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (143/1024:ℚ) (24199723691,24199723694)) (right:=powerIntervalFromScaled (143/1024:ℚ) (24199723691,24199723694)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(24199723691/5000000000000:ℚ), (12099861847/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(10424657608411/1250000000000:ℚ), (83397260867291/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) (right:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(8344566031467/1000000000000:ℚ), (83445660314679/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20003792384533/10000000000000:ℚ), (20003792384537/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8344566031467/1000000000000:ℚ) (20003792384533,20003792384536)) (right:=powerIntervalFromScaled (83445660314679/10000000000000:ℚ) (20003792384534,20003792384537)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(14319306287399/10000000000000:ℚ), (7159653143701/5000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) (right:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(111387/50000:ℚ), (111387/50000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(61387/50000:ℚ), (61387/50000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(1052657317943/625000000000:ℚ), (4210629271773/2500000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(22281624223359/10000000000000:ℚ), (4456324844673/2000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-5439107136277/10000000000000:ℚ), (-5439107136267/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(1167/1024:ℚ), (1167/1024:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(8159487518259/5000000000000:ℚ), (8159487518261/5000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(2719829172753/5000000000000:ℚ), (1359914586377/2500000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(551209229/10000000000000:ℚ), (551209241/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip6 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (439/512 : ℝ)≤t) (hhi : t≤(221/256 : ℝ)) : cyclicRatio (153/50 : ℝ) t≤(111387/100000 : ℝ) := by
  have hp : 1<(153/50 : ℝ) := by norm_num
  have hi : t∈Set.Icc (439/512 : ℝ) (221/256 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound6 (881/1024 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (551209229/10000000000000 : ℝ)≤cyclicLineDeficit (153/50 : ℝ) (111387/100000 : ℝ) (881/1024 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_midpoint hp (by norm_num : 0<(439/512 : ℝ)) hi
    (L:=(60124290261/10000000000000 : ℝ)) (by norm_num)
  · intro u hu
    have bound := cyclicSlopeBound6 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have lo : (-14779732781/5000000000000 : ℝ)≤cyclicLineSlope (153/50 : ℝ) (111387/100000 : ℝ) u := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.1
    have hi : cyclicLineSlope (153/50 : ℝ) (111387/100000 : ℝ) u≤(60124290261/10000000000000 : ℝ) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.2
    exact abs_le.mpr ⟨by linarith only [lo],by linarith only [hi]⟩
  · rw [show ((439/512 : ℝ)+(221/256 : ℝ))/2=(881/1024 : ℝ) by norm_num]
    linarith only [value]

private theorem cyclicSlopeBound7 (t : ℝ) (htI : (⟨(221/256:ℚ), (445/512:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(3141620359/2500000000000:ℚ), (51229237931/5000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (153/50 : ℝ) (111387/100000 : ℝ) t) := by
  let p : ℝ := (153/50 : ℝ)
  have hpI : (⟨(153/50:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(153/50 : ℝ) := by norm_num
  let v0 : ℝ := (111387/100000 : ℝ)
  have h0 : (⟨(111387/100000:ℚ), (111387/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (111387/100000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(50/153:ℚ), (50/153:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(67/512:ℚ), (35/256:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(67/512:ℚ), (35/256:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(6377141648757/10000000000000:ℚ), (260420725431/400000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (221/256:ℚ) (6377141648757,6377141648760)) (right:=powerIntervalFromScaled (445/512:ℚ) (6510518135772,6510518135775)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(26377141648757/10000000000000:ℚ), (1060420725431/400000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(1372954425903/1000000000000:ℚ), (13752193231651/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26377141648757/10000000000000:ℚ) (13729544259030,13729544259033)) (right:=powerIntervalFromScaled (1060420725431/400000000000:ℚ) (13752193231648,13752193231651)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(3966914237/2000000000000:ℚ), (22679523299/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (67/512:ℚ) (19834571185,19834571188)) (right:=powerIntervalFromScaled (35/256:ℚ) (22679523296,22679523299)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(3966914237/1000000000000:ℚ), (22679523299/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(10424657608411/1250000000000:ℚ), (83397260867291/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) (right:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(41718465004829/5000000000000:ℚ), (83442619913889/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(200031084227/100000000000:ℚ), (400071083893/200000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41718465004829/5000000000000:ℚ) (20003108422700,20003108422703)) (right:=powerIntervalFromScaled (83442619913889/10000000000000:ℚ) (20003554194647,20003554194650)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(14319306287399/10000000000000:ℚ), (7159653143701/5000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) (right:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(111387/50000:ℚ), (111387/50000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(61387/50000:ℚ), (61387/50000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(103/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(1477419241703/2000000000000:ℚ), (7490753450599/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (221/256:ℚ) (7387096208515,7387096208518)) (right:=powerIntervalFromScaled (445/512:ℚ) (7490753450596,7490753450599)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(19211957185977/10000000000000:ℚ), (9638650973421/5000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1372954425903/1000000000000:ℚ) (19211957185977,19211957185980)) (right:=powerIntervalFromScaled (13752193231651/10000000000000:ℚ) (19277301946839,19277301946842)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(1916008845243/5000000000000:ℚ), (779801180909/2000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(-35/256:ℚ), (-67/512:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (35/256 : ℝ)
  have h46 : (⟨(35/256:ℚ), (35/256:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (35/256:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(165884513263/10000000000000:ℚ), (82942256633/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (35/256:ℚ) (165884513263,165884513266)) (right:=powerIntervalFromScaled (35/256:ℚ) (165884513263,165884513266)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v52 : ℝ := v50 - v48
  have h52 : (⟨(-82942256633/5000000000000:ℚ), (-165884513263/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h48) (by decide +kernel) (by decide +kernel)
  have h52SignedLo : signedNormPower p (-35/256 : ℝ)=v52 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v52,v48,v36,v46,v2,v50]
  have h52Lo : (-82942256633/5000000000000 : ℝ)≤v52 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h52.1
  let v58 : ℝ := (67/512 : ℝ)
  have h58 : (⟨(67/512:ℚ), (67/512:ℚ)⟩ : RatInterval).Contains v58 := by simpa [v58,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (67/512:ℚ)
  let v60 : ℝ := v58 ^ v36
  have h60 : (⟨(151571648467/10000000000000:ℚ), (15157164847/1000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (67/512:ℚ) (151571648467,151571648470)) (right:=powerIntervalFromScaled (67/512:ℚ) (151571648467,151571648470)) h58 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v50 - v60
  have h62 : (⟨(-15157164847/1000000000000:ℚ), (-151571648467/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h60) (by decide +kernel) (by decide +kernel)
  have h62SignedHi : signedNormPower p (-67/512 : ℝ)=v62 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v62,v60,v36,v58,v2,v50]
  have h62Hi : v62≤(-151571648467/10000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h62.2
  have h44Lo : (-35/256 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(-67/512 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v70 : ℝ := signedNormPower p v44
  have h70 : (⟨(-82942256633/5000000000000:ℚ), (-151571648467/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := by
    have hl := h52Lo.trans_eq h52SignedLo.symm
    have hu := h62SignedHi.trans_le h62Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v72 : ℝ := v4 * v70
  have h72 : (⟨(-82942256633/2500000000000:ℚ), (-151571648467/5000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v28 ^ v36
  have h74 : (⟨(20855991040611/5000000000000:ℚ), (20856948495741/5000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (200031084227/100000000000:ℚ) (41711982081222,41711982081225)) (right:=powerIntervalFromScaled (400071083893/200000000000:ℚ) (41713896991479,41713896991482)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v72 / v74
  have h76 : (⟨(-79538063161/10000000000000:ℚ), (-36336007757/5000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h72 h74 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v34 * v42
  have h78 : (⟨(4704721399317/10000000000000:ℚ), (4786965509247/10000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v0 * v76
  have h80 : (⟨(-44297531207/5000000000000:ℚ), (-252959931/31250000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h76) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(4785668577237/10000000000000:ℚ), (4875560571661/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 / v6
  have h84 : (⟨(4773102095799/10000000000000:ℚ), (4773102095801/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v82 - v84
  have h86 : (⟨(3141620359/2500000000000:ℚ), (51229237931/5000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h82 h84) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v58,v60,v62,v70,v72,v74,v76,v78,v80,v82,v84,v86,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h86

private theorem cyclicDeficitBound7 (t : ℝ) (htI : (⟨(221/256:ℚ), (221/256:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(125281149/2000000000000:ℚ), (626405757/10000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (153/50 : ℝ) (111387/100000 : ℝ) t) := by
  let p : ℝ := (153/50 : ℝ)
  have hpI : (⟨(153/50:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(153/50 : ℝ) := by norm_num
  let v0 : ℝ := (111387/100000 : ℝ)
  have h0 : (⟨(111387/100000:ℚ), (111387/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (111387/100000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(50/153:ℚ), (50/153:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(35/256:ℚ), (35/256:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(35/256:ℚ), (35/256:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(6377141648757/10000000000000:ℚ), (159428541219/250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (221/256:ℚ) (6377141648757,6377141648760)) (right:=powerIntervalFromScaled (221/256:ℚ) (6377141648757,6377141648760)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(26377141648757/10000000000000:ℚ), (659428541219/250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(1372954425903/1000000000000:ℚ), (13729544259033/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26377141648757/10000000000000:ℚ) (13729544259030,13729544259033)) (right:=powerIntervalFromScaled (659428541219/250000000000:ℚ) (13729544259030,13729544259033)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(708735103/312500000000:ℚ), (22679523299/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (35/256:ℚ) (22679523296,22679523299)) (right:=powerIntervalFromScaled (35/256:ℚ) (22679523296,22679523299)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(708735103/156250000000:ℚ), (22679523299/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(10424657608411/1250000000000:ℚ), (83397260867291/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) (right:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(2086065497847/250000000000:ℚ), (83442619913889/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(10001777097323/5000000000000:ℚ), (400071083893/200000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2086065497847/250000000000:ℚ) (20003554194646,20003554194649)) (right:=powerIntervalFromScaled (83442619913889/10000000000000:ℚ) (20003554194647,20003554194650)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(14319306287399/10000000000000:ℚ), (7159653143701/5000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) (right:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(111387/50000:ℚ), (111387/50000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(61387/50000:ℚ), (61387/50000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(16856310668581/10000000000000:ℚ), (8428155334293/5000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(2228135891079/1000000000000:ℚ), (4456271782159/2000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-2712524121107/5000000000000:ℚ), (-1356262060551/2500000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(291/256:ℚ), (291/256:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(16277023943879/10000000000000:ℚ), (16277023943883/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(5425674647959/10000000000000:ℚ), (5425674647961/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(125281149/2000000000000:ℚ), (626405757/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip7 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (221/256 : ℝ)≤t) (hhi : t≤(445/512 : ℝ)) : cyclicRatio (153/50 : ℝ) t≤(111387/100000 : ℝ) := by
  have hp : 1<(153/50 : ℝ) := by norm_num
  have hi : t∈Set.Icc (221/256 : ℝ) (445/512 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound7 (221/256 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (125281149/2000000000000 : ℝ)≤cyclicLineDeficit (153/50 : ℝ) (111387/100000 : ℝ) (221/256 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_left hp (by norm_num : 0<(221/256 : ℝ)) hi
  · intro u hu
    have bound := cyclicSlopeBound7 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have sign : (3141620359/2500000000000 : ℝ)≤cyclicLineSlope (153/50 : ℝ) (111387/100000 : ℝ) u := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.1
    linarith only [sign]
  · linarith only [value]

private theorem cyclicSlopeBound8 (t : ℝ) (htI : (⟨(445/512:ℚ), (7/8:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(13745873511/2500000000000:ℚ), (72541133283/5000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (153/50 : ℝ) (111387/100000 : ℝ) t) := by
  let p : ℝ := (153/50 : ℝ)
  have hpI : (⟨(153/50:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(153/50 : ℝ) := by norm_num
  let v0 : ℝ := (111387/100000 : ℝ)
  have h0 : (⟨(111387/100000:ℚ), (111387/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (111387/100000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(50/153:ℚ), (50/153:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(1/8:ℚ), (67/512:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(1/8:ℚ), (67/512:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(1627629533943/2500000000000:ℚ), (3322879914369/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (445/512:ℚ) (6510518135772,6510518135775)) (right:=powerIntervalFromScaled (7/8:ℚ) (6645759828735,6645759828738)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(6627629533943/2500000000000:ℚ), (13322879914369/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(13752193231647/10000000000000:ℚ), (13775080747119/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6627629533943/2500000000000:ℚ) (13752193231647,13752193231650)) (right:=powerIntervalFromScaled (13322879914369/5000000000000:ℚ) (13775080747116,13775080747119)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(3448058579/2000000000000:ℚ), (4958642797/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/8:ℚ) (17240292895,17240292898)) (right:=powerIntervalFromScaled (67/512:ℚ) (19834571185,19834571188)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(3448058579/1000000000000:ℚ), (4958642797/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(10424657608411/1250000000000:ℚ), (83397260867291/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) (right:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(41715870726539/5000000000000:ℚ), (83436930009667/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20002701910677/10000000000000:ℚ), (20003108422703/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41715870726539/5000000000000:ℚ) (20002701910677,20002701910680)) (right:=powerIntervalFromScaled (83436930009667/10000000000000:ℚ) (20003108422700,20003108422703)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(14319306287399/10000000000000:ℚ), (7159653143701/5000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) (right:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(111387/50000:ℚ), (111387/50000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(61387/50000:ℚ), (61387/50000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(103/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(1872688362649/2500000000000:ℚ), (3797577044993/5000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (445/512:ℚ) (7490753450596,7490753450599)) (right:=powerIntervalFromScaled (7/8:ℚ) (7595154089983,7595154089986)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(4819325486707/2500000000000:ℚ), (9671725457697/5000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13752193231647/10000000000000:ℚ) (19277301946828,19277301946831)) (right:=powerIntervalFromScaled (13775080747119/10000000000000:ℚ) (19343450915391,19343450915394)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(774500215433/2000000000000:ℚ), (3939946633059/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(-67/512:ℚ), (-1/8:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (67/512 : ℝ)
  have h46 : (⟨(67/512:ℚ), (67/512:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (67/512:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(151571648467/10000000000000:ℚ), (15157164847/1000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (67/512:ℚ) (151571648467,151571648470)) (right:=powerIntervalFromScaled (67/512:ℚ) (151571648467,151571648470)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v52 : ℝ := v50 - v48
  have h52 : (⟨(-15157164847/1000000000000:ℚ), (-151571648467/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h48) (by decide +kernel) (by decide +kernel)
  have h52SignedLo : signedNormPower p (-67/512 : ℝ)=v52 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v52,v48,v36,v46,v2,v50]
  have h52Lo : (-15157164847/1000000000000 : ℝ)≤v52 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h52.1
  let v58 : ℝ := (1/8 : ℝ)
  have h58 : (⟨(1/8:ℚ), (1/8:ℚ)⟩ : RatInterval).Contains v58 := by simpa [v58,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/8:ℚ)
  let v60 : ℝ := v58 ^ v36
  have h60 : (⟨(137922343169/10000000000000:ℚ), (34480585793/2500000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/8:ℚ) (137922343169,137922343172)) (right:=powerIntervalFromScaled (1/8:ℚ) (137922343169,137922343172)) h58 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v50 - v60
  have h62 : (⟨(-34480585793/2500000000000:ℚ), (-137922343169/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h60) (by decide +kernel) (by decide +kernel)
  have h62SignedHi : signedNormPower p (-1/8 : ℝ)=v62 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v62,v60,v36,v58,v2,v50]
  have h62Hi : v62≤(-137922343169/10000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h62.2
  have h44Lo : (-67/512 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(-1/8 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v70 : ℝ := signedNormPower p v44
  have h70 : (⟨(-15157164847/1000000000000:ℚ), (-137922343169/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := by
    have hl := h52Lo.trans_eq h52SignedLo.symm
    have hu := h62SignedHi.trans_le h62Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v72 : ℝ := v4 * v70
  have h72 : (⟨(-15157164847/500000000000:ℚ), (-137922343169/5000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v28 ^ v36
  have h74 : (⟨(8342047171989/2000000000000:ℚ), (20855991040619/5000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (20002701910677/10000000000000:ℚ) (41710235859945,41710235859948)) (right:=powerIntervalFromScaled (20003108422703/10000000000000:ℚ) (41711982081235,41711982081238)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v72 / v74
  have h76 : (⟨(-7267839433/1000000000000:ℚ), (-66130802847/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h72 h74 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v34 * v42
  have h78 : (⟨(2377212236239/5000000000000:ℚ), (604653759909/1250000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v0 * v76
  have h80 : (⟨(-80954283093/10000000000000:ℚ), (-73661117367/10000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h76) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(965617117969/2000000000000:ℚ), (983636872473/2000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 / v6
  have h84 : (⟨(4773102095799/10000000000000:ℚ), (4773102095801/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v82 - v84
  have h86 : (⟨(13745873511/2500000000000:ℚ), (72541133283/5000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h82 h84) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v58,v60,v62,v70,v72,v74,v76,v78,v80,v82,v84,v86,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h86

private theorem cyclicDeficitBound8 (t : ℝ) (htI : (⟨(445/512:ℚ), (445/512:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(240648073/2500000000000:ℚ), (192518461/2000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (153/50 : ℝ) (111387/100000 : ℝ) t) := by
  let p : ℝ := (153/50 : ℝ)
  have hpI : (⟨(153/50:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(153/50 : ℝ) := by norm_num
  let v0 : ℝ := (111387/100000 : ℝ)
  have h0 : (⟨(111387/100000:ℚ), (111387/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (111387/100000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(50/153:ℚ), (50/153:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(67/512:ℚ), (67/512:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(67/512:ℚ), (67/512:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(1627629533943/2500000000000:ℚ), (260420725431/400000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (445/512:ℚ) (6510518135772,6510518135775)) (right:=powerIntervalFromScaled (445/512:ℚ) (6510518135772,6510518135775)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(6627629533943/2500000000000:ℚ), (1060420725431/400000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(13752193231647/10000000000000:ℚ), (13752193231651/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6627629533943/2500000000000:ℚ) (13752193231647,13752193231650)) (right:=powerIntervalFromScaled (1060420725431/400000000000:ℚ) (13752193231648,13752193231651)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(3966914237/2000000000000:ℚ), (4958642797/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (67/512:ℚ) (19834571185,19834571188)) (right:=powerIntervalFromScaled (67/512:ℚ) (19834571185,19834571188)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(3966914237/1000000000000:ℚ), (4958642797/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(10424657608411/1250000000000:ℚ), (83397260867291/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) (right:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(41718465004829/5000000000000:ℚ), (83436930009667/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(200031084227/100000000000:ℚ), (20003108422703/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41718465004829/5000000000000:ℚ) (20003108422700,20003108422703)) (right:=powerIntervalFromScaled (83436930009667/10000000000000:ℚ) (20003108422700,20003108422703)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(14319306287399/10000000000000:ℚ), (7159653143701/5000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) (right:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(111387/50000:ℚ), (111387/50000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(61387/50000:ℚ), (61387/50000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(8442058859111/5000000000000:ℚ), (4221029429557/2500000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(2785107797349/1250000000000:ℚ), (22280862378797/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-215869786423/400000000000:ℚ), (-1349186165141/2500000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(579/512:ℚ), (579/512:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(16193121758601/10000000000000:ℚ), (3238624351721/2000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(5397707252867/10000000000000:ℚ), (5397707252869/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(240648073/2500000000000:ℚ), (192518461/2000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip8 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (445/512 : ℝ)≤t) (hhi : t≤(7/8 : ℝ)) : cyclicRatio (153/50 : ℝ) t≤(111387/100000 : ℝ) := by
  have hp : 1<(153/50 : ℝ) := by norm_num
  have hi : t∈Set.Icc (445/512 : ℝ) (7/8 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound8 (445/512 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (240648073/2500000000000 : ℝ)≤cyclicLineDeficit (153/50 : ℝ) (111387/100000 : ℝ) (445/512 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_left hp (by norm_num : 0<(445/512 : ℝ)) hi
  · intro u hu
    have bound := cyclicSlopeBound8 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have sign : (13745873511/2500000000000 : ℝ)≤cyclicLineSlope (153/50 : ℝ) (111387/100000 : ℝ) u := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.1
    linarith only [sign]
  · linarith only [value]

private theorem cyclicSlopeBound9 (t : ℝ) (htI : (⟨(7/8:ℚ), (115/128:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(28599722861/10000000000000:ℚ), (97759208491/2500000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (153/50 : ℝ) (111387/100000 : ℝ) t) := by
  let p : ℝ := (153/50 : ℝ)
  have hpI : (⟨(153/50:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(153/50 : ℝ) := by norm_num
  let v0 : ℝ := (111387/100000 : ℝ)
  have h0 : (⟨(111387/100000:ℚ), (111387/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (111387/100000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(50/153:ℚ), (50/153:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(13/128:ℚ), (1/8:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(13/128:ℚ), (1/8:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(1329151965747/2000000000000:ℚ), (1801411342919/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7/8:ℚ) (6645759828735,6645759828738)) (right:=powerIntervalFromScaled (115/128:ℚ) (7205645371673,7205645371676)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(5329151965747/2000000000000:ℚ), (6801411342919/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(3443770186779/2500000000000:ℚ), (866813073547/625000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5329151965747/2000000000000:ℚ) (13775080747116,13775080747119)) (right:=powerIntervalFromScaled (6801411342919/2500000000000:ℚ) (13869009176749,13869009176752)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(1826560857/2000000000000:ℚ), (8620146449/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13/128:ℚ) (9132804285,9132804288)) (right:=powerIntervalFromScaled (1/8:ℚ) (17240292895,17240292898)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(1826560857/1000000000000:ℚ), (8620146449/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(10424657608411/1250000000000:ℚ), (83397260867291/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) (right:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(41707763237929/5000000000000:ℚ), (83431741453087/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20001431393083/10000000000000:ℚ), (20002701910681/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41707763237929/5000000000000:ℚ) (20001431393083,20001431393086)) (right:=powerIntervalFromScaled (83431741453087/10000000000000:ℚ) (20002701910678,20002701910681)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(14319306287399/10000000000000:ℚ), (7159653143701/5000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) (right:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(111387/50000:ℚ), (111387/50000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(61387/50000:ℚ), (61387/50000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(103/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(7595154089983/10000000000000:ℚ), (2005049146901/2500000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7/8:ℚ) (7595154089983,7595154089986)) (right:=powerIntervalFromScaled (115/128:ℚ) (8020196587601,8020196587604)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(19343450915383/10000000000000:ℚ), (3923228404419/2000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3443770186779/2500000000000:ℚ) (19343450915383,19343450915386)) (right:=powerIntervalFromScaled (866813073547/625000000000:ℚ) (19616142022092,19616142022095)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(387188983513/1000000000000:ℚ), (1036551934643/2500000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(-1/8:ℚ), (-13/128:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (1/8 : ℝ)
  have h46 : (⟨(1/8:ℚ), (1/8:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/8:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(137922343169/10000000000000:ℚ), (34480585793/2500000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/8:ℚ) (137922343169,137922343172)) (right:=powerIntervalFromScaled (1/8:ℚ) (137922343169,137922343172)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v52 : ℝ := v50 - v48
  have h52 : (⟨(-34480585793/2500000000000:ℚ), (-137922343169/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h48) (by decide +kernel) (by decide +kernel)
  have h52SignedLo : signedNormPower p (-1/8 : ℝ)=v52 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v52,v48,v36,v46,v2,v50]
  have h52Lo : (-34480585793/2500000000000 : ℝ)≤v52 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h52.1
  let v58 : ℝ := (13/128 : ℝ)
  have h58 : (⟨(13/128:ℚ), (13/128:ℚ)⟩ : RatInterval).Contains v58 := by simpa [v58,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (13/128:ℚ)
  let v60 : ℝ := v58 ^ v36
  have h60 : (⟨(1798459921/200000000000:ℚ), (89922996053/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13/128:ℚ) (89922996050,89922996053)) (right:=powerIntervalFromScaled (13/128:ℚ) (89922996050,89922996053)) h58 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v50 - v60
  have h62 : (⟨(-89922996053/10000000000000:ℚ), (-1798459921/200000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h60) (by decide +kernel) (by decide +kernel)
  have h62SignedHi : signedNormPower p (-13/128 : ℝ)=v62 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v62,v60,v36,v58,v2,v50]
  have h62Hi : v62≤(-1798459921/200000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h62.2
  have h44Lo : (-1/8 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(-13/128 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v70 : ℝ := signedNormPower p v44
  have h70 : (⟨(-34480585793/2500000000000:ℚ), (-1798459921/200000000000:ℚ)⟩ : RatInterval).Contains v70 := by
    have hl := h52Lo.trans_eq h52SignedLo.symm
    have hu := h62SignedHi.trans_le h62Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v72 : ℝ := v4 * v70
  have h72 : (⟨(-34480585793/1250000000000:ℚ), (-1798459921/100000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v28 ^ v36
  have h74 : (⟨(41704778441351/10000000000000:ℚ), (8342047171993/2000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (20001431393083/10000000000000:ℚ) (41704778441351,41704778441354)) (right:=powerIntervalFromScaled (20002701910681/10000000000000:ℚ) (41710235859962,41710235859965)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v72 / v74
  have h76 : (⟨(-66142225581/10000000000000:ℚ), (-43117951359/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h72 h74 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v34 * v42
  have h78 : (⟨(2376837013091/5000000000000:ℚ), (1018093017791/2000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v0 * v76
  have h80 : (⟨(-9209230101/1250000000000:ℚ), (-300173703/62500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h76) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(2400850909331/5000000000000:ℚ), (5164138929763/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 / v6
  have h84 : (⟨(4773102095799/10000000000000:ℚ), (4773102095801/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v82 - v84
  have h86 : (⟨(28599722861/10000000000000:ℚ), (97759208491/2500000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h82 h84) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v58,v60,v62,v70,v72,v74,v76,v78,v80,v82,v84,v86,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h86

private theorem cyclicDeficitBound9 (t : ℝ) (htI : (⟨(7/8:ℚ), (7/8:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(1547916987/10000000000000:ℚ), (1547916999/10000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (153/50 : ℝ) (111387/100000 : ℝ) t) := by
  let p : ℝ := (153/50 : ℝ)
  have hpI : (⟨(153/50:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(153/50 : ℝ) := by norm_num
  let v0 : ℝ := (111387/100000 : ℝ)
  have h0 : (⟨(111387/100000:ℚ), (111387/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (111387/100000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(50/153:ℚ), (50/153:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(1/8:ℚ), (1/8:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(1/8:ℚ), (1/8:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(1329151965747/2000000000000:ℚ), (3322879914369/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7/8:ℚ) (6645759828735,6645759828738)) (right:=powerIntervalFromScaled (7/8:ℚ) (6645759828735,6645759828738)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(5329151965747/2000000000000:ℚ), (13322879914369/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(3443770186779/2500000000000:ℚ), (13775080747119/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5329151965747/2000000000000:ℚ) (13775080747116,13775080747119)) (right:=powerIntervalFromScaled (13322879914369/5000000000000:ℚ) (13775080747116,13775080747119)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(3448058579/2000000000000:ℚ), (8620146449/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/8:ℚ) (17240292895,17240292898)) (right:=powerIntervalFromScaled (1/8:ℚ) (17240292895,17240292898)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(3448058579/1000000000000:ℚ), (8620146449/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(10424657608411/1250000000000:ℚ), (83397260867291/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) (right:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(41715870726539/5000000000000:ℚ), (83431741453087/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20002701910677/10000000000000:ℚ), (20002701910681/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41715870726539/5000000000000:ℚ) (20002701910677,20002701910680)) (right:=powerIntervalFromScaled (83431741453087/10000000000000:ℚ) (20002701910678,20002701910681)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(14319306287399/10000000000000:ℚ), (7159653143701/5000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) (right:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(111387/50000:ℚ), (111387/50000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(61387/50000:ℚ), (61387/50000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(1057013602279/625000000000:ℚ), (4228054409117/2500000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(4456081915449/2000000000000:ℚ), (22280409577251/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-5368191940787/10000000000000:ℚ), (-5368191940777/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(9/8:ℚ), (9/8:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(16109219573323/10000000000000:ℚ), (1006826223333/625000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(2684869928887/5000000000000:ℚ), (335608741111/625000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(1547916987/10000000000000:ℚ), (1547916999/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip9 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (7/8 : ℝ)≤t) (hhi : t≤(115/128 : ℝ)) : cyclicRatio (153/50 : ℝ) t≤(111387/100000 : ℝ) := by
  have hp : 1<(153/50 : ℝ) := by norm_num
  have hi : t∈Set.Icc (7/8 : ℝ) (115/128 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound9 (7/8 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (1547916987/10000000000000 : ℝ)≤cyclicLineDeficit (153/50 : ℝ) (111387/100000 : ℝ) (7/8 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_left hp (by norm_num : 0<(7/8 : ℝ)) hi
  · intro u hu
    have bound := cyclicSlopeBound9 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have sign : (28599722861/10000000000000 : ℝ)≤cyclicLineSlope (153/50 : ℝ) (111387/100000 : ℝ) u := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.1
    linarith only [sign]
  · linarith only [value]

private theorem cyclicSlopeBound10 (t : ℝ) (htI : (⟨(115/128:ℚ), (59/64:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(8100038203/400000000000:ℚ), (284061254139/5000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (153/50 : ℝ) (111387/100000 : ℝ) t) := by
  let p : ℝ := (153/50 : ℝ)
  have hpI : (⟨(153/50:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(153/50 : ℝ) := by norm_num
  let v0 : ℝ := (111387/100000 : ℝ)
  have h0 : (⟨(111387/100000:ℚ), (111387/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (111387/100000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(50/153:ℚ), (50/153:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(5/64:ℚ), (13/128:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(5/64:ℚ), (13/128:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(7205645371673/10000000000000:ℚ), (974555211491/1250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (115/128:ℚ) (7205645371673,7205645371676)) (right:=powerIntervalFromScaled (59/64:ℚ) (7796441691925,7796441691928)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(27205645371673/10000000000000:ℚ), (3474555211491/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(3467252294187/2500000000000:ℚ), (6983361358701/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (27205645371673/10000000000000:ℚ) (13869009176748,13869009176751)) (right:=powerIntervalFromScaled (3474555211491/1250000000000:ℚ) (13966722717399,13966722717402)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(2046008799/5000000000000:ℚ), (142700067/156250000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/64:ℚ) (4092017598,4092017601)) (right:=powerIntervalFromScaled (13/128:ℚ) (9132804285,9132804288)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(2046008799/2500000000000:ℚ), (142700067/78125000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(10424657608411/1250000000000:ℚ), (83397260867291/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) (right:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(20851361225621/2500000000000:ℚ), (83415526475867/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(10000320685947/5000000000000:ℚ), (10000715696543/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (20851361225621/2500000000000:ℚ) (20000641371894,20000641371897)) (right:=powerIntervalFromScaled (83415526475867/10000000000000:ℚ) (20001431393083,20001431393086)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(14319306287399/10000000000000:ℚ), (7159653143701/5000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) (right:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(111387/50000:ℚ), (111387/50000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(61387/50000:ℚ), (61387/50000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(103/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(8020196587601/10000000000000:ℚ), (8457157089549/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (115/128:ℚ) (8020196587601,8020196587604)) (right:=powerIntervalFromScaled (59/64:ℚ) (8457157089546,8457157089549)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(61300443819/31250000000:ℚ), (4975476755421/2500000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3467252294187/2500000000000:ℚ) (19616142022080,19616142022083)) (right:=powerIntervalFromScaled (6983361358701/5000000000000:ℚ) (19901907021681,19901907021684)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(4029863358753/10000000000000:ℚ), (107783134421/250000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(-13/128:ℚ), (-5/64:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (13/128 : ℝ)
  have h46 : (⟨(13/128:ℚ), (13/128:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (13/128:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(1798459921/200000000000:ℚ), (89922996053/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13/128:ℚ) (89922996050,89922996053)) (right:=powerIntervalFromScaled (13/128:ℚ) (89922996050,89922996053)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v52 : ℝ := v50 - v48
  have h52 : (⟨(-89922996053/10000000000000:ℚ), (-1798459921/200000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h48) (by decide +kernel) (by decide +kernel)
  have h52SignedLo : signedNormPower p (-13/128 : ℝ)=v52 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v52,v48,v36,v46,v2,v50]
  have h52Lo : (-89922996053/10000000000000 : ℝ)≤v52 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h52.1
  let v58 : ℝ := (5/64 : ℝ)
  have h58 : (⟨(5/64:ℚ), (5/64:ℚ)⟩ : RatInterval).Contains v58 := by simpa [v58,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5/64:ℚ)
  let v60 : ℝ := v58 ^ v36
  have h60 : (⟨(52377825267/10000000000000:ℚ), (5237782527/1000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/64:ℚ) (52377825267,52377825270)) (right:=powerIntervalFromScaled (5/64:ℚ) (52377825267,52377825270)) h58 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v50 - v60
  have h62 : (⟨(-5237782527/1000000000000:ℚ), (-52377825267/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h60) (by decide +kernel) (by decide +kernel)
  have h62SignedHi : signedNormPower p (-5/64 : ℝ)=v62 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v62,v60,v36,v58,v2,v50]
  have h62Hi : v62≤(-52377825267/10000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h62.2
  have h44Lo : (-13/128 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(-5/64 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v70 : ℝ := signedNormPower p v44
  have h70 : (⟨(-89922996053/10000000000000:ℚ), (-52377825267/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := by
    have hl := h52Lo.trans_eq h52SignedLo.symm
    have hu := h62SignedHi.trans_le h62Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v72 : ℝ := v4 * v70
  have h72 : (⟨(-89922996053/5000000000000:ℚ), (-52377825267/5000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v28 ^ v36
  have h74 : (⟨(41701385146409/10000000000000:ℚ), (41704778441367/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (10000320685947/5000000000000:ℚ) (41701385146409,41701385146412)) (right:=powerIntervalFromScaled (10000715696543/5000000000000:ℚ) (41704778441364,41704778441367)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v72 / v74
  have h76 : (⟨(-43127102727/10000000000000:ℚ), (-12559190391/5000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h72 h74 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v34 * v42
  have h78 : (⟨(197904977603/400000000000:ℚ), (2646593309081/5000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v0 * v76
  have h80 : (⟨(-9607597183/2000000000000:ℚ), (-27978610801/10000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h76) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(1243900762719/2500000000000:ℚ), (5341224604077/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 / v6
  have h84 : (⟨(4773102095799/10000000000000:ℚ), (4773102095801/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v82 - v84
  have h86 : (⟨(8100038203/400000000000:ℚ), (284061254139/5000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h82 h84) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v58,v60,v62,v70,v72,v74,v76,v78,v80,v82,v84,v86,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h86

private theorem cyclicDeficitBound10 (t : ℝ) (htI : (⟨(115/128:ℚ), (115/128:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(6413218247/10000000000000:ℚ), (6413218259/10000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (153/50 : ℝ) (111387/100000 : ℝ) t) := by
  let p : ℝ := (153/50 : ℝ)
  have hpI : (⟨(153/50:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(153/50 : ℝ) := by norm_num
  let v0 : ℝ := (111387/100000 : ℝ)
  have h0 : (⟨(111387/100000:ℚ), (111387/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (111387/100000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(50/153:ℚ), (50/153:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(13/128:ℚ), (13/128:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(13/128:ℚ), (13/128:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(7205645371673/10000000000000:ℚ), (1801411342919/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (115/128:ℚ) (7205645371673,7205645371676)) (right:=powerIntervalFromScaled (115/128:ℚ) (7205645371673,7205645371676)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(27205645371673/10000000000000:ℚ), (6801411342919/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(3467252294187/2500000000000:ℚ), (866813073547/625000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (27205645371673/10000000000000:ℚ) (13869009176748,13869009176751)) (right:=powerIntervalFromScaled (6801411342919/2500000000000:ℚ) (13869009176749,13869009176752)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(1826560857/2000000000000:ℚ), (142700067/156250000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13/128:ℚ) (9132804285,9132804288)) (right:=powerIntervalFromScaled (13/128:ℚ) (9132804285,9132804288)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(1826560857/1000000000000:ℚ), (142700067/78125000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(10424657608411/1250000000000:ℚ), (83397260867291/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) (right:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(41707763237929/5000000000000:ℚ), (83415526475867/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20001431393083/10000000000000:ℚ), (10000715696543/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41707763237929/5000000000000:ℚ) (20001431393083,20001431393086)) (right:=powerIntervalFromScaled (83415526475867/10000000000000:ℚ) (20001431393083,20001431393086)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(14319306287399/10000000000000:ℚ), (7159653143701/5000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) (right:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(111387/50000:ℚ), (111387/50000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(61387/50000:ℚ), (61387/50000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(851376866333/500000000000:ℚ), (8513768663333/5000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(22278994385813/10000000000000:ℚ), (22278994385817/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-5251457059157/10000000000000:ℚ), (-5251457059147/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(141/128:ℚ), (141/128:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(3943402708053/2500000000000:ℚ), (15773610832217/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(1314467569351/2500000000000:ℚ), (2628935138703/5000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(6413218247/10000000000000:ℚ), (6413218259/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip10 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (115/128 : ℝ)≤t) (hhi : t≤(59/64 : ℝ)) : cyclicRatio (153/50 : ℝ) t≤(111387/100000 : ℝ) := by
  have hp : 1<(153/50 : ℝ) := by norm_num
  have hi : t∈Set.Icc (115/128 : ℝ) (59/64 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound10 (115/128 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (6413218247/10000000000000 : ℝ)≤cyclicLineDeficit (153/50 : ℝ) (111387/100000 : ℝ) (115/128 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_left hp (by norm_num : 0<(115/128 : ℝ)) hi
  · intro u hu
    have bound := cyclicSlopeBound10 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have sign : (8100038203/400000000000 : ℝ)≤cyclicLineSlope (153/50 : ℝ) (111387/100000 : ℝ) u := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.1
    linarith only [sign]
  · linarith only [value]

private theorem cyclicSlopeBound11 (t : ℝ) (htI : (⟨(59/64:ℚ), (31/32:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(292833739767/10000000000000:ℚ), (1033283782879/10000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (153/50 : ℝ) (111387/100000 : ℝ) t) := by
  let p : ℝ := (153/50 : ℝ)
  have hpI : (⟨(153/50:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(153/50 : ℝ) := by norm_num
  let v0 : ℝ := (111387/100000 : ℝ)
  have h0 : (⟨(111387/100000:ℚ), (111387/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (111387/100000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(50/153:ℚ), (50/153:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(1/32:ℚ), (5/64:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(1/32:ℚ), (5/64:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(311857667677/400000000000:ℚ), (9074189602393/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (59/64:ℚ) (7796441691925,7796441691928)) (right:=powerIntervalFromScaled (31/32:ℚ) (9074189602390,9074189602393)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(1111857667677/400000000000:ℚ), (29074189602393/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(13966722717399/10000000000000:ℚ), (14173368473139/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1111857667677/400000000000:ℚ) (13966722717399,13966722717402)) (right:=powerIntervalFromScaled (29074189602393/10000000000000:ℚ) (14173368473136,14173368473139)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(123939879/5000000000000:ℚ), (4092017601/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/32:ℚ) (247879758,247879761)) (right:=powerIntervalFromScaled (5/64:ℚ) (4092017598,4092017601)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(123939879/2500000000000:ℚ), (4092017601/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(10424657608411/1250000000000:ℚ), (83397260867291/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) (right:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(20849439156701/2500000000000:ℚ), (83405444902493/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(10000019426607/5000000000000:ℚ), (10000320685949/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (20849439156701/2500000000000:ℚ) (20000038853214,20000038853217)) (right:=powerIntervalFromScaled (83405444902493/10000000000000:ℚ) (20000641371895,20000641371898)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(14319306287399/10000000000000:ℚ), (7159653143701/5000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) (right:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(111387/50000:ℚ), (111387/50000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(61387/50000:ℚ), (61387/50000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(103/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(4228578544773/5000000000000:ℚ), (4683452698009/5000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (59/64:ℚ) (8457157089546,8457157089549)) (right:=powerIntervalFromScaled (31/32:ℚ) (9366905396015,9366905396018)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(2487738377709/1250000000000:ℚ), (320519581071/156250000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13966722717399/10000000000000:ℚ) (19901907021672,19901907021675)) (right:=powerIntervalFromScaled (14173368473139/10000000000000:ℚ) (20513253188541,20513253188544)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(515347139957/1250000000000:ℚ), (2353268303841/5000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(-5/64:ℚ), (-1/32:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (5/64 : ℝ)
  have h46 : (⟨(5/64:ℚ), (5/64:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5/64:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(52377825267/10000000000000:ℚ), (5237782527/1000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/64:ℚ) (52377825267,52377825270)) (right:=powerIntervalFromScaled (5/64:ℚ) (52377825267,52377825270)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v52 : ℝ := v50 - v48
  have h52 : (⟨(-5237782527/1000000000000:ℚ), (-52377825267/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h48) (by decide +kernel) (by decide +kernel)
  have h52SignedLo : signedNormPower p (-5/64 : ℝ)=v52 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v52,v48,v36,v46,v2,v50]
  have h52Lo : (-5237782527/1000000000000 : ℝ)≤v52 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h52.1
  let v58 : ℝ := (1/32 : ℝ)
  have h58 : (⟨(1/32:ℚ), (1/32:ℚ)⟩ : RatInterval).Contains v58 := by simpa [v58,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/32:ℚ)
  let v60 : ℝ := v58 ^ v36
  have h60 : (⟨(7932152307/10000000000000:ℚ), (793215231/1000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/32:ℚ) (7932152307,7932152310)) (right:=powerIntervalFromScaled (1/32:ℚ) (7932152307,7932152310)) h58 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v50 - v60
  have h62 : (⟨(-793215231/1000000000000:ℚ), (-7932152307/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h60) (by decide +kernel) (by decide +kernel)
  have h62SignedHi : signedNormPower p (-1/32 : ℝ)=v62 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v62,v60,v36,v58,v2,v50]
  have h62Hi : v62≤(-7932152307/10000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h62.2
  have h44Lo : (-5/64 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(-1/32 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v70 : ℝ := signedNormPower p v44
  have h70 : (⟨(-5237782527/1000000000000:ℚ), (-7932152307/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := by
    have hl := h52Lo.trans_eq h52SignedLo.symm
    have hu := h62SignedHi.trans_le h62Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v72 : ℝ := v4 * v70
  have h72 : (⟨(-5237782527/500000000000:ℚ), (-7932152307/5000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v28 ^ v36
  have h74 : (⟨(20849398653387/5000000000000:ℚ), (41701385146429/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (10000019426607/5000000000000:ℚ) (41698797306774,41698797306777)) (right:=powerIntervalFromScaled (10000320685949/5000000000000:ℚ) (41701385146426,41701385146429)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v72 / v74
  have h76 : (⟨(-78506199/31250000000:ℚ), (-3804263229/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h72 h74 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v34 * v42
  have h78 : (⟨(2530849190443/5000000000000:ℚ), (1444600813679/2500000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v0 * v76
  have h80 : (⟨(-13991311981/5000000000000:ℚ), (-2118727341/5000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h76) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(316620989723/625000000000:ℚ), (2903192939339/5000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 / v6
  have h84 : (⟨(4773102095799/10000000000000:ℚ), (4773102095801/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v82 - v84
  have h86 : (⟨(292833739767/10000000000000:ℚ), (1033283782879/10000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h82 h84) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v58,v60,v62,v70,v72,v74,v76,v78,v80,v82,v84,v86,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h86

private theorem cyclicDeficitBound11 (t : ℝ) (htI : (⟨(59/64:ℚ), (59/64:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(1923805147/1250000000000:ℚ), (15390441189/10000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (153/50 : ℝ) (111387/100000 : ℝ) t) := by
  let p : ℝ := (153/50 : ℝ)
  have hpI : (⟨(153/50:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(153/50 : ℝ) := by norm_num
  let v0 : ℝ := (111387/100000 : ℝ)
  have h0 : (⟨(111387/100000:ℚ), (111387/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (111387/100000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(50/153:ℚ), (50/153:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(5/64:ℚ), (5/64:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(5/64:ℚ), (5/64:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(311857667677/400000000000:ℚ), (974555211491/1250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (59/64:ℚ) (7796441691925,7796441691928)) (right:=powerIntervalFromScaled (59/64:ℚ) (7796441691925,7796441691928)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(1111857667677/400000000000:ℚ), (3474555211491/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(13966722717399/10000000000000:ℚ), (6983361358701/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1111857667677/400000000000:ℚ) (13966722717399,13966722717402)) (right:=powerIntervalFromScaled (3474555211491/1250000000000:ℚ) (13966722717399,13966722717402)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(2046008799/5000000000000:ℚ), (4092017601/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/64:ℚ) (4092017598,4092017601)) (right:=powerIntervalFromScaled (5/64:ℚ) (4092017598,4092017601)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(2046008799/2500000000000:ℚ), (4092017601/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(10424657608411/1250000000000:ℚ), (83397260867291/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) (right:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(20851361225621/2500000000000:ℚ), (83405444902493/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(10000320685947/5000000000000:ℚ), (10000320685949/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (20851361225621/2500000000000:ℚ) (20000641371894,20000641371897)) (right:=powerIntervalFromScaled (83405444902493/10000000000000:ℚ) (20000641371895,20000641371898)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(14319306287399/10000000000000:ℚ), (7159653143701/5000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) (right:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(111387/50000:ℚ), (111387/50000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(61387/50000:ℚ), (61387/50000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(17147504149059/10000000000000:ℚ), (2143438018633/1250000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(22278114404911/10000000000000:ℚ), (22278114404917/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-2565305127929/5000000000000:ℚ), (-5130610255847/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(69/64:ℚ), (69/64:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(7719001045551/5000000000000:ℚ), (7719001045553/5000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(2573000348517/5000000000000:ℚ), (1286500174259/2500000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(1923805147/1250000000000:ℚ), (15390441189/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip11 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (59/64 : ℝ)≤t) (hhi : t≤(31/32 : ℝ)) : cyclicRatio (153/50 : ℝ) t≤(111387/100000 : ℝ) := by
  have hp : 1<(153/50 : ℝ) := by norm_num
  have hi : t∈Set.Icc (59/64 : ℝ) (31/32 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound11 (59/64 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (1923805147/1250000000000 : ℝ)≤cyclicLineDeficit (153/50 : ℝ) (111387/100000 : ℝ) (59/64 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_left hp (by norm_num : 0<(59/64 : ℝ)) hi
  · intro u hu
    have bound := cyclicSlopeBound11 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have sign : (292833739767/10000000000000 : ℝ)≤cyclicLineSlope (153/50 : ℝ) (111387/100000 : ℝ) u := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.1
    linarith only [sign]
  · linarith only [value]

private theorem cyclicSlopeBound12 (t : ℝ) (htI : (⟨(31/32:ℚ), (17/16:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(115184240151/2500000000000:ℚ), (1006190659097/5000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (153/50 : ℝ) (111387/100000 : ℝ) t) := by
  let p : ℝ := (153/50 : ℝ)
  have hpI : (⟨(153/50:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(153/50 : ℝ) := by norm_num
  let v0 : ℝ := (111387/100000 : ℝ)
  have h0 : (⟨(111387/100000:ℚ), (111387/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (111387/100000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(50/153:ℚ), (50/153:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(-1/16:ℚ), (1/32:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(0:ℚ), (1/16:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(907418960239/1000000000000:ℚ), (12038338544943/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (31/32:ℚ) (9074189602390,9074189602393)) (right:=powerIntervalFromScaled (17/16:ℚ) (12038338544940,12038338544943)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(2907418960239/1000000000000:ℚ), (32038338544943/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(885835529571/625000000000:ℚ), (585209841153/400000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2907418960239/1000000000000:ℚ) (14173368473136,14173368473139)) (right:=powerIntervalFromScaled (32038338544943/10000000000000:ℚ) (14630246028822,14630246028825)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(0:ℚ), (2067249299/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (1/16:ℚ) (2067249296,2067249299)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(0:ℚ), (2067249299/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(10424657608411/1250000000000:ℚ), (83397260867291/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) (right:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(10424657608411/1250000000000:ℚ), (83401395365889/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(9999999999999/5000000000000:ℚ), (2500040502553/1250000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (10424657608411/1250000000000:ℚ) (19999999999998,20000000000001)) (right:=powerIntervalFromScaled (83401395365889/10000000000000:ℚ) (20000324020421,20000324020424)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(14319306287399/10000000000000:ℚ), (7159653143701/5000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) (right:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(111387/50000:ℚ), (111387/50000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(61387/50000:ℚ), (61387/50000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(103/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(1873381079203/2000000000000:ℚ), (2832550245869/2500000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (31/32:ℚ) (9366905396015,9366905396018)) (right:=powerIntervalFromScaled (17/16:ℚ) (11330200983473,11330200983476)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(5128313297133/2500000000000:ℚ), (10949350572039/5000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (885835529571/625000000000:ℚ) (20513253188532,20513253188535)) (right:=powerIntervalFromScaled (585209841153/400000000000:ℚ) (21898701144075,21898701144078)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(2138689718259/5000000000000:ℚ), (5523356475613/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(-1/32:ℚ), (1/16:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (1/32 : ℝ)
  have h46 : (⟨(1/32:ℚ), (1/32:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/32:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(7932152307/10000000000000:ℚ), (793215231/1000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/32:ℚ) (7932152307,7932152310)) (right:=powerIntervalFromScaled (1/32:ℚ) (7932152307,7932152310)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v52 : ℝ := v50 - v48
  have h52 : (⟨(-793215231/1000000000000:ℚ), (-7932152307/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h48) (by decide +kernel) (by decide +kernel)
  have h52SignedLo : signedNormPower p (-1/32 : ℝ)=v52 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v52,v48,v36,v46,v2,v50]
  have h52Lo : (-793215231/1000000000000 : ℝ)≤v52 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h52.1
  let v58 : ℝ := (1/16 : ℝ)
  have h58 : (⟨(1/16:ℚ), (1/16:ℚ)⟩ : RatInterval).Contains v58 := by simpa [v58,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/16:ℚ)
  let v60 : ℝ := v58 ^ v36
  have h60 : (⟨(33075988763/10000000000000:ℚ), (16537994383/5000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/16:ℚ) (33075988763,33075988766)) (right:=powerIntervalFromScaled (1/16:ℚ) (33075988763,33075988766)) h58 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h60SignedHi : signedNormPower p (1/16 : ℝ)=v60 := by
    rw [signedNormPower_of_nonneg hp (by norm_num)] <;>
      norm_num [v60,v36,v58,v2,v50]
  have h60Hi : v60≤(16537994383/5000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h60.2
  have h44Lo : (-1/32 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(1/16 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v68 : ℝ := signedNormPower p v44
  have h68 : (⟨(-793215231/1000000000000:ℚ), (16537994383/5000000000000:ℚ)⟩ : RatInterval).Contains v68 := by
    have hl := h52Lo.trans_eq h52SignedLo.symm
    have hu := h60SignedHi.trans_le h60Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v68,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v68,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v70 : ℝ := v4 * v68
  have h70 : (⟨(-793215231/500000000000:ℚ), (16537994383/2500000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h68) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v28 ^ v36
  have h72 : (⟨(8339726086727/2000000000000:ℚ), (41700022100011/10000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (9999999999999/5000000000000:ℚ) (41698630433635,41698630433638)) (right:=powerIntervalFromScaled (2500040502553/1250000000000:ℚ) (41700022100008,41700022100011)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v70 / v72
  have h74 : (⟨(-3804514551/10000000000000:ℚ), (7932152309/5000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h70 h72 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v34 * v42
  have h76 : (⟨(525150982939/1000000000000:ℚ), (678124567937/1000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v0 * v74
  have h78 : (⟨(-4237734623/10000000000000:ℚ), (3534154597/2000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h74) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v76 - v78
  have h80 : (⟨(1046767811281/2000000000000:ℚ), (6785483413993/10000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h76 h78) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v30 / v6
  have h82 : (⟨(4773102095799/10000000000000:ℚ), (4773102095801/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v80 - v82
  have h84 : (⟨(115184240151/2500000000000:ℚ), (1006190659097/5000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h80 h82) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v58,v60,v68,v70,v72,v74,v76,v78,v80,v82,v84,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h84

private theorem cyclicDeficitBound12 (t : ℝ) (htI : (⟨(31/32:ℚ), (31/32:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(23014834033/5000000000000:ℚ), (23014834039/5000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (153/50 : ℝ) (111387/100000 : ℝ) t) := by
  let p : ℝ := (153/50 : ℝ)
  have hpI : (⟨(153/50:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(153/50 : ℝ) := by norm_num
  let v0 : ℝ := (111387/100000 : ℝ)
  have h0 : (⟨(111387/100000:ℚ), (111387/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (111387/100000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(50/153:ℚ), (50/153:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(1/32:ℚ), (1/32:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(1/32:ℚ), (1/32:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(907418960239/1000000000000:ℚ), (9074189602393/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (31/32:ℚ) (9074189602390,9074189602393)) (right:=powerIntervalFromScaled (31/32:ℚ) (9074189602390,9074189602393)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(2907418960239/1000000000000:ℚ), (29074189602393/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(885835529571/625000000000:ℚ), (14173368473139/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2907418960239/1000000000000:ℚ) (14173368473136,14173368473139)) (right:=powerIntervalFromScaled (29074189602393/10000000000000:ℚ) (14173368473136,14173368473139)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(123939879/5000000000000:ℚ), (247879761/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/32:ℚ) (247879758,247879761)) (right:=powerIntervalFromScaled (1/32:ℚ) (247879758,247879761)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(123939879/2500000000000:ℚ), (247879761/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(10424657608411/1250000000000:ℚ), (83397260867291/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) (right:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(20849439156701/2500000000000:ℚ), (83397756626813/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(10000019426607/5000000000000:ℚ), (10000019426609/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (20849439156701/2500000000000:ℚ) (20000038853214,20000038853217)) (right:=powerIntervalFromScaled (83397756626813/10000000000000:ℚ) (20000038853215,20000038853218)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(14319306287399/10000000000000:ℚ), (7159653143701/5000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) (right:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(111387/50000:ℚ), (111387/50000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(61387/50000:ℚ), (61387/50000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(17401211409207/10000000000000:ℚ), (4350302852303/2500000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(22277443277429/10000000000000:ℚ), (11138721638717/5000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-4876231868227/10000000000000:ℚ), (-4876231868217/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(33/32:ℚ), (33/32:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(184584807611/125000000000:ℚ), (3691696152221/2500000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(4922261536293/10000000000000:ℚ), (984452307259/2000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(23014834033/5000000000000:ℚ), (23014834039/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip12 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (31/32 : ℝ)≤t) (hhi : t≤(17/16 : ℝ)) : cyclicRatio (153/50 : ℝ) t≤(111387/100000 : ℝ) := by
  have hp : 1<(153/50 : ℝ) := by norm_num
  have hi : t∈Set.Icc (31/32 : ℝ) (17/16 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound12 (31/32 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (23014834033/5000000000000 : ℝ)≤cyclicLineDeficit (153/50 : ℝ) (111387/100000 : ℝ) (31/32 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_left hp (by norm_num : 0<(31/32 : ℝ)) hi
  · intro u hu
    have bound := cyclicSlopeBound12 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have sign : (115184240151/2500000000000 : ℝ)≤cyclicLineSlope (153/50 : ℝ) (111387/100000 : ℝ) u := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.1
    linarith only [sign]
  · linarith only [value]

private theorem cyclicSlopeBound13 (t : ℝ) (htI : (⟨(17/16:ℚ), (5/4:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(204631807473/5000000000000:ℚ), (817484412557/2000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (153/50 : ℝ) (111387/100000 : ℝ) t) := by
  let p : ℝ := (153/50 : ℝ)
  have hpI : (⟨(153/50:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(153/50 : ℝ) := by norm_num
  let v0 : ℝ := (111387/100000 : ℝ)
  have h0 : (⟨(111387/100000:ℚ), (111387/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (111387/100000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(50/153:ℚ), (50/153:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(-1/4:ℚ), (-1/16:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(1/16:ℚ), (1/4:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(601916927247/500000000000:ℚ), (19794504724557/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/16:ℚ) (12038338544940,12038338544943)) (right:=powerIntervalFromScaled (5/4:ℚ) (19794504724554,19794504724557)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(1601916927247/500000000000:ℚ), (39794504724557/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(14630246028821/10000000000000:ℚ), (15704373737771/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1601916927247/500000000000:ℚ) (14630246028821,14630246028824)) (right:=powerIntervalFromScaled (39794504724557/10000000000000:ℚ) (15704373737768,15704373737771)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(129203081/625000000000:ℚ), (35944830103/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/16:ℚ) (2067249296,2067249299)) (right:=powerIntervalFromScaled (1/4:ℚ) (143779320409,143779320412)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(129203081/312500000000:ℚ), (35944830103/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(10424657608411/1250000000000:ℚ), (83397260867291/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) (right:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(2085034884147/250000000000:ℚ), (16736963901623/2000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20000324020421/10000000000000:ℚ), (20022510224631/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2085034884147/250000000000:ℚ) (20000324020421,20000324020424)) (right:=powerIntervalFromScaled (16736963901623/2000000000000:ℚ) (20022510224628,20022510224631)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(14319306287399/10000000000000:ℚ), (7159653143701/5000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) (right:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(111387/50000:ℚ), (111387/50000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(61387/50000:ℚ), (61387/50000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(103/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(11330200983473/10000000000000:ℚ), (7917801889823/5000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/16:ℚ) (11330200983473,11330200983476)) (right:=powerIntervalFromScaled (5/4:ℚ) (15835603779643,15835603779646)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(21898701144063/10000000000000:ℚ), (12669879547269/5000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (14630246028821/10000000000000:ℚ) (21898701144063,21898701144066)) (right:=powerIntervalFromScaled (15704373737771/10000000000000:ℚ) (25339759094535,25339759094538)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(4471313614783/10000000000000:ℚ), (7231298183153/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(1/16:ℚ), (1/4:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (1/16 : ℝ)
  have h46 : (⟨(1/16:ℚ), (1/16:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/16:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(33075988763/10000000000000:ℚ), (16537994383/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/16:ℚ) (33075988763,33075988766)) (right:=powerIntervalFromScaled (1/16:ℚ) (33075988763,33075988766)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  have h48SignedLo : signedNormPower p (1/16 : ℝ)=v48 := by
    rw [signedNormPower_of_nonneg hp (by norm_num)] <;>
      norm_num [v48,v36,v46,v2,v50]
  have h48Lo : (33075988763/10000000000000 : ℝ)≤v48 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.1
  let v56 : ℝ := (1/4 : ℝ)
  have h56 : (⟨(1/4:ℚ), (1/4:ℚ)⟩ : RatInterval).Contains v56 := by simpa [v56,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/4:ℚ)
  let v58 : ℝ := v56 ^ v36
  have h58 : (⟨(575117281639/10000000000000:ℚ), (287558640821/5000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/4:ℚ) (575117281639,575117281642)) (right:=powerIntervalFromScaled (1/4:ℚ) (575117281639,575117281642)) h56 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h58SignedHi : signedNormPower p (1/4 : ℝ)=v58 := by
    rw [signedNormPower_of_nonneg hp (by norm_num)] <;>
      norm_num [v58,v36,v56,v2,v50]
  have h58Hi : v58≤(287558640821/5000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h58.2
  have h44Lo : (1/16 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(1/4 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v66 : ℝ := signedNormPower p v44
  have h66 : (⟨(33075988763/10000000000000:ℚ), (287558640821/5000000000000:ℚ)⟩ : RatInterval).Contains v66 := by
    have hl := h48Lo.trans_eq h48SignedLo.symm
    have hu := h58SignedHi.trans_le h58Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v66,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v66,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v68 : ℝ := v4 * v66
  have h68 : (⟨(33075988763/5000000000000:ℚ), (287558640821/2500000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h66) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v28 ^ v36
  have h70 : (⟨(8340004419999/2000000000000:ℚ), (41795368597283/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (20000324020421/10000000000000:ℚ) (41700022099995,41700022099998)) (right:=powerIntervalFromScaled (20022510224631/10000000000000:ℚ) (41795368597280,41795368597283)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 / v70
  have h72 : (⟨(7913792813/5000000000000:ℚ), (275835480501/10000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h68 h70 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v34 * v42
  have h74 : (⟨(5489610577413/10000000000000:ℚ), (1775630806277/2000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v0 * v72
  have h76 : (⟨(17629872801/10000000000000:ℚ), (153622433333/5000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h72) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v74 - v76
  have h78 : (⟨(5182365710747/10000000000000:ℚ), (1107565519823/1250000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h74 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v30 / v6
  have h80 : (⟨(4773102095799/10000000000000:ℚ), (4773102095801/10000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(204631807473/5000000000000:ℚ), (817484412557/2000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v56,v58,v66,v68,v70,v72,v74,v76,v78,v80,v82,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h82

private theorem cyclicDeficitBound13 (t : ℝ) (htI : (⟨(17/16:ℚ), (17/16:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(79580278803/5000000000000:ℚ), (79580278809/5000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (153/50 : ℝ) (111387/100000 : ℝ) t) := by
  let p : ℝ := (153/50 : ℝ)
  have hpI : (⟨(153/50:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(153/50 : ℝ) := by norm_num
  let v0 : ℝ := (111387/100000 : ℝ)
  have h0 : (⟨(111387/100000:ℚ), (111387/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (111387/100000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(50/153:ℚ), (50/153:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(-1/16:ℚ), (-1/16:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(1/16:ℚ), (1/16:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(601916927247/500000000000:ℚ), (12038338544943/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/16:ℚ) (12038338544940,12038338544943)) (right:=powerIntervalFromScaled (17/16:ℚ) (12038338544940,12038338544943)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(1601916927247/500000000000:ℚ), (32038338544943/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(14630246028821/10000000000000:ℚ), (585209841153/400000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1601916927247/500000000000:ℚ) (14630246028821,14630246028824)) (right:=powerIntervalFromScaled (32038338544943/10000000000000:ℚ) (14630246028822,14630246028825)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(129203081/625000000000:ℚ), (2067249299/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/16:ℚ) (2067249296,2067249299)) (right:=powerIntervalFromScaled (1/16:ℚ) (2067249296,2067249299)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(129203081/312500000000:ℚ), (2067249299/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(10424657608411/1250000000000:ℚ), (83397260867291/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) (right:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(2085034884147/250000000000:ℚ), (83401395365889/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20000324020421/10000000000000:ℚ), (2500040502553/1250000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2085034884147/250000000000:ℚ) (20000324020421,20000324020424)) (right:=powerIntervalFromScaled (83401395365889/10000000000000:ℚ) (20000324020421,20000324020424)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(14319306287399/10000000000000:ℚ), (7159653143701/5000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) (right:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(111387/50000:ℚ), (111387/50000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(61387/50000:ℚ), (61387/50000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(561316820607/312500000000:ℚ), (1796213825943/1000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(11138880458313/5000000000000:ℚ), (2227776091663/1000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-2157811328603/5000000000000:ℚ), (-1078905664299/2500000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(15/16:ℚ), (15/16:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(3356087411109/2500000000000:ℚ), (335608741111/250000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(1118695803703/2500000000000:ℚ), (2237391607407/5000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(79580278803/5000000000000:ℚ), (79580278809/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip13 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (17/16 : ℝ)≤t) (hhi : t≤(5/4 : ℝ)) : cyclicRatio (153/50 : ℝ) t≤(111387/100000 : ℝ) := by
  have hp : 1<(153/50 : ℝ) := by norm_num
  have hi : t∈Set.Icc (17/16 : ℝ) (5/4 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound13 (17/16 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (79580278803/5000000000000 : ℝ)≤cyclicLineDeficit (153/50 : ℝ) (111387/100000 : ℝ) (17/16 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_left hp (by norm_num : 0<(17/16 : ℝ)) hi
  · intro u hu
    have bound := cyclicSlopeBound13 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have sign : (204631807473/5000000000000 : ℝ)≤cyclicLineSlope (153/50 : ℝ) (111387/100000 : ℝ) u := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.1
    linarith only [sign]
  · linarith only [value]

private theorem cyclicSlopeBound14 (t : ℝ) (htI : (⟨(5/4:ℚ), (23/16:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(803978353199/10000000000000:ℚ), (2577950192743/5000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (153/50 : ℝ) (111387/100000 : ℝ) t) := by
  let p : ℝ := (153/50 : ℝ)
  have hpI : (⟨(153/50:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(153/50 : ℝ) := by norm_num
  let v0 : ℝ := (111387/100000 : ℝ)
  have h0 : (⟨(111387/100000:ℚ), (111387/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (111387/100000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(50/153:ℚ), (50/153:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(-7/16:ℚ), (-1/4:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(1/4:ℚ), (7/16:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(9897252362277/5000000000000:ℚ), (7589620138781/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/4:ℚ) (19794504724554,19794504724557)) (right:=powerIntervalFromScaled (23/16:ℚ) (30358480555121,30358480555124)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(19897252362277/5000000000000:ℚ), (12589620138781/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(1963046717221/1250000000000:ℚ), (16960376780641/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (19897252362277/5000000000000:ℚ) (15704373737768,15704373737771)) (right:=powerIntervalFromScaled (12589620138781/2500000000000:ℚ) (16960376780638,16960376780641)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(143779320409/10000000000000:ℚ), (3112811987/39062500000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/4:ℚ) (143779320409,143779320412)) (right:=powerIntervalFromScaled (7/16:ℚ) (796879868669,796879868672)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(143779320409/5000000000000:ℚ), (3112811987/19531250000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(10424657608411/1250000000000:ℚ), (83397260867291/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) (right:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(41842409754053/5000000000000:ℚ), (16998204120927/2000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(5005627556157/2500000000000:ℚ), (1257756871069/625000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41842409754053/5000000000000:ℚ) (20022510224628,20022510224631)) (right:=powerIntervalFromScaled (16998204120927/2000000000000:ℚ) (20124109937101,20124109937104)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(14319306287399/10000000000000:ℚ), (7159653143701/5000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) (right:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(111387/50000:ℚ), (111387/50000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(61387/50000:ℚ), (61387/50000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(103/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(15835603779643/10000000000000:ℚ), (21118942994869/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/4:ℚ) (15835603779643,15835603779646)) (right:=powerIntervalFromScaled (23/16:ℚ) (21118942994866,21118942994869)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(1013590363781/400000000000:ℚ), (593836813963/200000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1963046717221/1250000000000:ℚ) (25339759094525,25339759094528)) (right:=powerIntervalFromScaled (16960376780641/10000000000000:ℚ) (29691840698147,29691840698150)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(5333318314829/10000000000000:ℚ), (8334310881209/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(1/4:ℚ), (7/16:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (1/4 : ℝ)
  have h46 : (⟨(1/4:ℚ), (1/4:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/4:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(575117281639/10000000000000:ℚ), (287558640821/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/4:ℚ) (575117281639,575117281642)) (right:=powerIntervalFromScaled (1/4:ℚ) (575117281639,575117281642)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  have h48SignedLo : signedNormPower p (1/4 : ℝ)=v48 := by
    rw [signedNormPower_of_nonneg hp (by norm_num)] <;>
      norm_num [v48,v36,v46,v2,v50]
  have h48Lo : (575117281639/10000000000000 : ℝ)≤v48 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.1
  let v56 : ℝ := (7/16 : ℝ)
  have h56 : (⟨(7/16:ℚ), (7/16:ℚ)⟩ : RatInterval).Contains v56 := by simpa [v56,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (7/16:ℚ)
  let v58 : ℝ := v56 ^ v36
  have h58 : (⟨(227679962477/1250000000000:ℚ), (1821439699819/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7/16:ℚ) (1821439699816,1821439699819)) (right:=powerIntervalFromScaled (7/16:ℚ) (1821439699816,1821439699819)) h56 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h58SignedHi : signedNormPower p (7/16 : ℝ)=v58 := by
    rw [signedNormPower_of_nonneg hp (by norm_num)] <;>
      norm_num [v58,v36,v56,v2,v50]
  have h58Hi : v58≤(1821439699819/10000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h58.2
  have h44Lo : (1/4 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(7/16 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v66 : ℝ := signedNormPower p v44
  have h66 : (⟨(575117281639/10000000000000:ℚ), (1821439699819/10000000000000:ℚ)⟩ : RatInterval).Contains v66 := by
    have hl := h48Lo.trans_eq h48SignedLo.symm
    have hu := h58SignedHi.trans_le h58Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v66,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v66,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v68 : ℝ := v4 * v66
  have h68 : (⟨(575117281639/5000000000000:ℚ), (1821439699819/5000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h66) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v28 ^ v36
  have h70 : (⟨(41795368597267/10000000000000:ℚ), (21116715439909/5000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5005627556157/2500000000000:ℚ) (41795368597267,41795368597270)) (right:=powerIntervalFromScaled (1257756871069/625000000000:ℚ) (42233430879815,42233430879818)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 / v70
  have h72 : (⟨(136175837401/5000000000000:ℚ), (87159882109/1000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h68 h70 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v34 * v42
  have h74 : (⟨(818491028481/1250000000000:ℚ), (639522927581/625000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v0 * v72
  have h76 : (⟨(303364360011/10000000000000:ℚ), (30338993089/312500000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h72) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v74 - v76
  have h78 : (⟨(5577080449/10000000000:ℚ), (1985800496257/2000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h74 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v30 / v6
  have h80 : (⟨(4773102095799/10000000000000:ℚ), (4773102095801/10000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(803978353199/10000000000000:ℚ), (2577950192743/5000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v56,v58,v66,v68,v70,v72,v74,v76,v78,v80,v82,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h82

private theorem cyclicDeficitBound14 (t : ℝ) (htI : (⟨(5/4:ℚ), (5/4:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(279120460373/5000000000000:ℚ), (139560230189/2500000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (153/50 : ℝ) (111387/100000 : ℝ) t) := by
  let p : ℝ := (153/50 : ℝ)
  have hpI : (⟨(153/50:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(153/50 : ℝ) := by norm_num
  let v0 : ℝ := (111387/100000 : ℝ)
  have h0 : (⟨(111387/100000:ℚ), (111387/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (111387/100000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(50/153:ℚ), (50/153:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(-1/4:ℚ), (-1/4:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(1/4:ℚ), (1/4:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(9897252362277/5000000000000:ℚ), (19794504724557/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/4:ℚ) (19794504724554,19794504724557)) (right:=powerIntervalFromScaled (5/4:ℚ) (19794504724554,19794504724557)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(19897252362277/5000000000000:ℚ), (39794504724557/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(1963046717221/1250000000000:ℚ), (15704373737771/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (19897252362277/5000000000000:ℚ) (15704373737768,15704373737771)) (right:=powerIntervalFromScaled (39794504724557/10000000000000:ℚ) (15704373737768,15704373737771)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(143779320409/10000000000000:ℚ), (35944830103/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/4:ℚ) (143779320409,143779320412)) (right:=powerIntervalFromScaled (1/4:ℚ) (143779320409,143779320412)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(143779320409/5000000000000:ℚ), (35944830103/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(10424657608411/1250000000000:ℚ), (83397260867291/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) (right:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(41842409754053/5000000000000:ℚ), (16736963901623/2000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(5005627556157/2500000000000:ℚ), (20022510224631/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41842409754053/5000000000000:ℚ) (20022510224628,20022510224631)) (right:=powerIntervalFromScaled (16736963901623/2000000000000:ℚ) (20022510224628,20022510224631)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(14319306287399/10000000000000:ℚ), (7159653143701/5000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) (right:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(111387/50000:ℚ), (111387/50000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(61387/50000:ℚ), (61387/50000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(19280887812807/10000000000000:ℚ), (19280887812811/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(11151236731953/5000000000000:ℚ), (2230247346391/1000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-3021585651103/10000000000000:ℚ), (-604317130219/2000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(3/4:ℚ), (3/4:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(10739479715549/10000000000000:ℚ), (335608741111/312500000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(3579826571849/10000000000000:ℚ), (3579826571851/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(279120460373/5000000000000:ℚ), (139560230189/2500000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip14 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (5/4 : ℝ)≤t) (hhi : t≤(23/16 : ℝ)) : cyclicRatio (153/50 : ℝ) t≤(111387/100000 : ℝ) := by
  have hp : 1<(153/50 : ℝ) := by norm_num
  have hi : t∈Set.Icc (5/4 : ℝ) (23/16 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound14 (5/4 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (279120460373/5000000000000 : ℝ)≤cyclicLineDeficit (153/50 : ℝ) (111387/100000 : ℝ) (5/4 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_left hp (by norm_num : 0<(5/4 : ℝ)) hi
  · intro u hu
    have bound := cyclicSlopeBound14 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have sign : (803978353199/10000000000000 : ℝ)≤cyclicLineSlope (153/50 : ℝ) (111387/100000 : ℝ) u := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.1
    linarith only [sign]
  · linarith only [value]

private theorem cyclicSlopeBound15 (t : ℝ) (htI : (⟨(23/16:ℚ), (13/8:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(640941912713/10000000000000:ℚ), (691371573077/1250000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (153/50 : ℝ) (111387/100000 : ℝ) t) := by
  let p : ℝ := (153/50 : ℝ)
  have hpI : (⟨(153/50:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(153/50 : ℝ) := by norm_num
  let v0 : ℝ := (111387/100000 : ℝ)
  have h0 : (⟨(111387/100000:ℚ), (111387/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (111387/100000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(50/153:ℚ), (50/153:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(-5/8:ℚ), (-7/16:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(7/16:ℚ), (5/8:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(30358480555121/10000000000000:ℚ), (22089266873653/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (23/16:ℚ) (30358480555121,30358480555124)) (right:=powerIntervalFromScaled (13/8:ℚ) (44178533747303,44178533747306)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(50358480555121/10000000000000:ℚ), (32089266873653/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(8480188390319/5000000000000:ℚ), (734366511729/400000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (50358480555121/10000000000000:ℚ) (16960376780638,16960376780641)) (right:=powerIntervalFromScaled (32089266873653/5000000000000:ℚ) (18359162793222,18359162793225)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(796879868669/10000000000000:ℚ), (1186759883881/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7/16:ℚ) (796879868669,796879868672)) (right:=powerIntervalFromScaled (5/8:ℚ) (2373519767759,2373519767762)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(796879868669/5000000000000:ℚ), (1186759883881/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(10424657608411/1250000000000:ℚ), (83397260867291/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) (right:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(42495510302313/5000000000000:ℚ), (17628860080563/2000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20124109937101/10000000000000:ℚ), (20365121475703/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (42495510302313/5000000000000:ℚ) (20124109937101,20124109937104)) (right:=powerIntervalFromScaled (17628860080563/2000000000000:ℚ) (20365121475700,20365121475703)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(14319306287399/10000000000000:ℚ), (7159653143701/5000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) (right:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(111387/50000:ℚ), (111387/50000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(61387/50000:ℚ), (61387/50000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(103/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(10559471497433/5000000000000:ℚ), (13593394999171/5000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (23/16:ℚ) (21118942994866,21118942994869)) (right:=powerIntervalFromScaled (13/8:ℚ) (27186789998339,27186789998342)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(3711480087267/1250000000000:ℚ), (17478611217231/5000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8480188390319/5000000000000:ℚ) (29691840698136,29691840698139)) (right:=powerIntervalFromScaled (734366511729/400000000000:ℚ) (34957222434459,34957222434462)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(151034189247/250000000000:ℚ), (9156316805933/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(7/16:ℚ), (5/8:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (7/16 : ℝ)
  have h46 : (⟨(7/16:ℚ), (7/16:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (7/16:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(227679962477/1250000000000:ℚ), (1821439699819/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7/16:ℚ) (1821439699816,1821439699819)) (right:=powerIntervalFromScaled (7/16:ℚ) (1821439699816,1821439699819)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  have h48SignedLo : signedNormPower p (7/16 : ℝ)=v48 := by
    rw [signedNormPower_of_nonneg hp (by norm_num)] <;>
      norm_num [v48,v36,v46,v2,v50]
  have h48Lo : (227679962477/1250000000000 : ℝ)≤v48 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.1
  let v56 : ℝ := (5/8 : ℝ)
  have h56 : (⟨(5/8:ℚ), (5/8:ℚ)⟩ : RatInterval).Contains v56 := by simpa [v56,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5/8:ℚ)
  let v58 : ℝ := v56 ^ v36
  have h58 : (⟨(759526325683/2000000000000:ℚ), (1898815814209/5000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/8:ℚ) (3797631628415,3797631628418)) (right:=powerIntervalFromScaled (5/8:ℚ) (3797631628415,3797631628418)) h56 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h58SignedHi : signedNormPower p (5/8 : ℝ)=v58 := by
    rw [signedNormPower_of_nonneg hp (by norm_num)] <;>
      norm_num [v58,v36,v56,v2,v50]
  have h58Hi : v58≤(1898815814209/5000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h58.2
  have h44Lo : (7/16 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(5/8 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v66 : ℝ := signedNormPower p v44
  have h66 : (⟨(227679962477/1250000000000:ℚ), (1898815814209/5000000000000:ℚ)⟩ : RatInterval).Contains v66 := by
    have hl := h48Lo.trans_eq h48SignedLo.symm
    have hu := h58SignedHi.trans_le h58Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v66,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v66,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v68 : ℝ := v4 * v66
  have h68 : (⟨(227679962477/625000000000:ℚ), (1898815814209/2500000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h66) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v28 ^ v36
  have h70 : (⟨(21116715439901/5000000000000:ℚ), (1352562218141/312500000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (20124109937101/10000000000000:ℚ) (42233430879802,42233430879805)) (right:=powerIntervalFromScaled (20365121475703/10000000000000:ℚ) (43281990980509,43281990980512)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 / v70
  have h72 : (⟨(420830848709/5000000000000:ℚ), (359680144313/2000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h68 h70 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v34 * v42
  have h74 : (⟨(1854307155061/2500000000000:ℚ), (11241576395317/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v0 * v72
  have h76 : (⟨(468750857451/5000000000000:ℚ), (200318461173/1000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h72) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v74 - v76
  have h78 : (⟨(2707022004257/5000000000000:ℚ), (2060814936083/2000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h74 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v30 / v6
  have h80 : (⟨(4773102095799/10000000000000:ℚ), (4773102095801/10000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(640941912713/10000000000000:ℚ), (691371573077/1250000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v56,v58,v66,v68,v70,v72,v74,v76,v78,v80,v82,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h82

private theorem cyclicDeficitBound15 (t : ℝ) (htI : (⟨(23/16:ℚ), (23/16:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(68260036369/625000000000:ℚ), (218432116383/2000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (153/50 : ℝ) (111387/100000 : ℝ) t) := by
  let p : ℝ := (153/50 : ℝ)
  have hpI : (⟨(153/50:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(153/50 : ℝ) := by norm_num
  let v0 : ℝ := (111387/100000 : ℝ)
  have h0 : (⟨(111387/100000:ℚ), (111387/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (111387/100000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(50/153:ℚ), (50/153:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(-7/16:ℚ), (-7/16:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(7/16:ℚ), (7/16:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(30358480555121/10000000000000:ℚ), (7589620138781/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (23/16:ℚ) (30358480555121,30358480555124)) (right:=powerIntervalFromScaled (23/16:ℚ) (30358480555121,30358480555124)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(50358480555121/10000000000000:ℚ), (12589620138781/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(8480188390319/5000000000000:ℚ), (16960376780641/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (50358480555121/10000000000000:ℚ) (16960376780638,16960376780641)) (right:=powerIntervalFromScaled (12589620138781/2500000000000:ℚ) (16960376780638,16960376780641)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(796879868669/10000000000000:ℚ), (3112811987/39062500000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7/16:ℚ) (796879868669,796879868672)) (right:=powerIntervalFromScaled (7/16:ℚ) (796879868669,796879868672)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(796879868669/5000000000000:ℚ), (3112811987/19531250000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(10424657608411/1250000000000:ℚ), (83397260867291/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) (right:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(42495510302313/5000000000000:ℚ), (16998204120927/2000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20124109937101/10000000000000:ℚ), (1257756871069/625000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (42495510302313/5000000000000:ℚ) (20124109937101,20124109937104)) (right:=powerIntervalFromScaled (16998204120927/2000000000000:ℚ) (20124109937101,20124109937104)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(14319306287399/10000000000000:ℚ), (7159653143701/5000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) (right:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(111387/50000:ℚ), (111387/50000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(61387/50000:ℚ), (61387/50000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(1041146649433/500000000000:ℚ), (4164586597733/2000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(11207821167819/5000000000000:ℚ), (22415642335643/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-1592709346983/10000000000000:ℚ), (-1592709346973/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(9/16:ℚ), (9/16:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(8054609786661/10000000000000:ℚ), (1006826223333/1250000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(2684869928887/10000000000000:ℚ), (335608741111/1250000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(68260036369/625000000000:ℚ), (218432116383/2000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip15 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (23/16 : ℝ)≤t) (hhi : t≤(13/8 : ℝ)) : cyclicRatio (153/50 : ℝ) t≤(111387/100000 : ℝ) := by
  have hp : 1<(153/50 : ℝ) := by norm_num
  have hi : t∈Set.Icc (23/16 : ℝ) (13/8 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound15 (23/16 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (68260036369/625000000000 : ℝ)≤cyclicLineDeficit (153/50 : ℝ) (111387/100000 : ℝ) (23/16 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_left hp (by norm_num : 0<(23/16 : ℝ)) hi
  · intro u hu
    have bound := cyclicSlopeBound15 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have sign : (640941912713/10000000000000 : ℝ)≤cyclicLineSlope (153/50 : ℝ) (111387/100000 : ℝ) u := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.1
    linarith only [sign]
  · linarith only [value]

private theorem cyclicSlopeBound16 (t : ℝ) (htI : (⟨(13/8:ℚ), (2:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(-2993952027523/10000000000000:ℚ), (4058218154121/5000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (153/50 : ℝ) (111387/100000 : ℝ) t) := by
  let p : ℝ := (153/50 : ℝ)
  have hpI : (⟨(153/50:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(153/50 : ℝ) := by norm_num
  let v0 : ℝ := (111387/100000 : ℝ)
  have h0 : (⟨(111387/100000:ℚ), (111387/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (111387/100000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(50/153:ℚ), (50/153:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(-1:ℚ), (-5/8:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(5/8:ℚ), (1:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(44178533747303/10000000000000:ℚ), (83397260867291/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13/8:ℚ) (44178533747303,44178533747306)) (right:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(64178533747303/10000000000000:ℚ), (103397260867291/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(9179581396611/5000000000000:ℚ), (2145551285221/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (64178533747303/10000000000000:ℚ) (18359162793222,18359162793225)) (right:=powerIntervalFromScaled (103397260867291/10000000000000:ℚ) (21455512852207,21455512852210)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(2373519767759/10000000000000:ℚ), (5000000000001/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/8:ℚ) (2373519767759,2373519767762)) (right:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(2373519767759/5000000000000:ℚ), (5000000000001/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(10424657608411/1250000000000:ℚ), (83397260867291/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) (right:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(44072150201403/5000000000000:ℚ), (20679452173459/2000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20365121475699/10000000000000:ℚ), (21455512852211/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44072150201403/5000000000000:ℚ) (20365121475699,20365121475702)) (right:=powerIntervalFromScaled (20679452173459/2000000000000:ℚ) (21455512852208,21455512852211)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(14319306287399/10000000000000:ℚ), (7159653143701/5000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) (right:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(111387/50000:ℚ), (111387/50000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(61387/50000:ℚ), (61387/50000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(103/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(27186789998339/10000000000000:ℚ), (20849315216823/5000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13/8:ℚ) (27186789998339,27186789998342)) (right:=powerIntervalFromScaled (2:ℚ) (41698630433643,41698630433646)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(34957222434447/10000000000000:ℚ), (1204786638981/250000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (9179581396611/5000000000000:ℚ) (34957222434447,34957222434450)) (right:=powerIntervalFromScaled (2145551285221/1000000000000:ℚ) (48191465559237,48191465559240)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(5641411748501/10000000000000:ℚ), (477138943311/400000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(5/8:ℚ), (1:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (5/8 : ℝ)
  have h46 : (⟨(5/8:ℚ), (5/8:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5/8:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(759526325683/2000000000000:ℚ), (1898815814209/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/8:ℚ) (3797631628415,3797631628418)) (right:=powerIntervalFromScaled (5/8:ℚ) (3797631628415,3797631628418)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  have h48SignedLo : signedNormPower p (5/8 : ℝ)=v48 := by
    rw [signedNormPower_of_nonneg hp (by norm_num)] <;>
      norm_num [v48,v36,v46,v2,v50]
  have h48Lo : (759526325683/2000000000000 : ℝ)≤v48 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.1
  let v56 : ℝ := v2 ^ v36
  have h56 : (⟨(9999999999999/10000000000000:ℚ), (5000000000001/5000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) (right:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) h2 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h56SignedHi : signedNormPower p (1 : ℝ)=v56 := by
    rw [signedNormPower_of_nonneg hp (by norm_num)] <;>
      norm_num [v56,v36,v2,v50]
  have h56Hi : v56≤(5000000000001/5000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h56.2
  have h44Lo : (5/8 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(1 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v64 : ℝ := signedNormPower p v44
  have h64 : (⟨(759526325683/2000000000000:ℚ), (5000000000001/5000000000000:ℚ)⟩ : RatInterval).Contains v64 := by
    have hl := h48Lo.trans_eq h48SignedLo.symm
    have hu := h56SignedHi.trans_le h56Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v64,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v64,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v66 : ℝ := v4 * v64
  have h66 : (⟨(759526325683/1000000000000:ℚ), (5000000000001/2500000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v28 ^ v36
  have h68 : (⟨(43281990980491/10000000000000:ℚ), (9638293111849/2000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (20365121475699/10000000000000:ℚ) (43281990980491,43281990980494)) (right:=powerIntervalFromScaled (21455512852211/10000000000000:ℚ) (48191465559242,48191465559245)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v66 / v68
  have h70 : (⟨(788029910347/5000000000000:ℚ), (4620859518459/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h68 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v34 * v42
  have h72 : (⟨(865773357513/1250000000000:ℚ), (14645064156517/10000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v0 * v70
  have h74 : (⟨(438881438119/2500000000000:ℚ), (2573518395913/5000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h70) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v72 - v74
  have h76 : (⟨(889575034139/5000000000000:ℚ), (12889538404041/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h72 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v30 / v6
  have h78 : (⟨(4773102095799/10000000000000:ℚ), (4773102095801/10000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v76 - v78
  have h80 : (⟨(-2993952027523/10000000000000:ℚ), (4058218154121/5000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h76 h78) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v56,v64,v66,v68,v70,v72,v74,v76,v78,v80,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h80

private theorem cyclicDeficitBound16 (t : ℝ) (htI : (⟨(29/16:ℚ), (29/16:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(1060320556249/5000000000000:ℚ), (212064111251/1000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (153/50 : ℝ) (111387/100000 : ℝ) t) := by
  let p : ℝ := (153/50 : ℝ)
  have hpI : (⟨(153/50:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(153/50 : ℝ) := by norm_num
  let v0 : ℝ := (111387/100000 : ℝ)
  have h0 : (⟨(111387/100000:ℚ), (111387/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (111387/100000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(50/153:ℚ), (50/153:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(-13/16:ℚ), (-13/16:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(13/16:ℚ), (13/16:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(30853236698427/5000000000000:ℚ), (61706473396857/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (29/16:ℚ) (61706473396854,61706473396857)) (right:=powerIntervalFromScaled (29/16:ℚ) (61706473396854,61706473396857)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(40853236698427/5000000000000:ℚ), (81706473396857/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(9933288116333/5000000000000:ℚ), (1986657623267/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (40853236698427/5000000000000:ℚ) (19866576232666,19866576232669)) (right:=powerIntervalFromScaled (81706473396857/10000000000000:ℚ) (19866576232667,19866576232670)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(2648680141761/5000000000000:ℚ), (211894411341/400000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13/16:ℚ) (5297360283522,5297360283525)) (right:=powerIntervalFromScaled (13/16:ℚ) (5297360283522,5297360283525)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(2648680141761/2500000000000:ℚ), (211894411341/200000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(10424657608411/1250000000000:ℚ), (83397260867291/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) (right:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(23497995358583/2500000000000:ℚ), (93991981434341/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20797135962323/10000000000000:ℚ), (10398567981163/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (23497995358583/2500000000000:ℚ) (20797135962323,20797135962326)) (right:=powerIntervalFromScaled (93991981434341/10000000000000:ℚ) (20797135962323,20797135962326)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(14319306287399/10000000000000:ℚ), (7159653143701/5000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) (right:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(111387/50000:ℚ), (111387/50000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(61387/50000:ℚ), (61387/50000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(24390990303893/10000000000000:ℚ), (24390990303899/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(1447831614647/625000000000:ℚ), (23165305834357/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(38302639673/312500000000:ℚ), (1225684469547/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(3/16:ℚ), (3/16:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(2684869928887/10000000000000:ℚ), (335608741111/1250000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(447478321481/5000000000000:ℚ), (894956642963/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(1060320556249/5000000000000:ℚ), (212064111251/1000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip16 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (13/8 : ℝ)≤t) (hhi : t≤(2 : ℝ)) : cyclicRatio (153/50 : ℝ) t≤(111387/100000 : ℝ) := by
  have hp : 1<(153/50 : ℝ) := by norm_num
  have hi : t∈Set.Icc (13/8 : ℝ) (2 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound16 (29/16 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (1060320556249/5000000000000 : ℝ)≤cyclicLineDeficit (153/50 : ℝ) (111387/100000 : ℝ) (29/16 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_midpoint hp (by norm_num : 0<(13/8 : ℝ)) hi
    (L:=(4058218154121/5000000000000 : ℝ)) (by norm_num)
  · intro u hu
    have bound := cyclicSlopeBound16 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have lo : (-2993952027523/10000000000000 : ℝ)≤cyclicLineSlope (153/50 : ℝ) (111387/100000 : ℝ) u := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.1
    have hi : cyclicLineSlope (153/50 : ℝ) (111387/100000 : ℝ) u≤(4058218154121/5000000000000 : ℝ) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.2
    exact abs_le.mpr ⟨by linarith only [lo],by linarith only [hi]⟩
  · rw [show ((13/8 : ℝ)+(2 : ℝ))/2=(29/16 : ℝ) by norm_num]
    linarith only [value]

private theorem capAt300CellNoncyclic61d20To153d50 : cyclicConstant (153/50 : ℝ)≤(111387/100000 : ℝ) := by
  refine HlawkaSchatten.DiagonalCutoff4.cyclicConstant_upper_of_ratios
    (p:=(153/50 : ℝ)) (K:=(111387/100000 : ℝ)) (by norm_num) ?_
  intro t ht
  by_cases h0 : t≤(11/16 : ℝ)
  · exact cyclicDerivativeStrip0 t ht (by linarith only [ht.1]) h0
  by_cases h1 : t≤(25/32 : ℝ)
  · exact cyclicDerivativeStrip1 t ht (by linarith only [h0]) h1
  by_cases h2 : t≤(53/64 : ℝ)
  · exact cyclicDerivativeStrip2 t ht (by linarith only [h1]) h2
  by_cases h3 : t≤(215/256 : ℝ)
  · exact cyclicDerivativeStrip3 t ht (by linarith only [h2]) h3
  by_cases h4 : t≤(109/128 : ℝ)
  · exact cyclicDerivativeStrip4 t ht (by linarith only [h3]) h4
  by_cases h5 : t≤(439/512 : ℝ)
  · exact cyclicDerivativeStrip5 t ht (by linarith only [h4]) h5
  by_cases h6 : t≤(221/256 : ℝ)
  · exact cyclicDerivativeStrip6 t ht (by linarith only [h5]) h6
  by_cases h7 : t≤(445/512 : ℝ)
  · exact cyclicDerivativeStrip7 t ht (by linarith only [h6]) h7
  by_cases h8 : t≤(7/8 : ℝ)
  · exact cyclicDerivativeStrip8 t ht (by linarith only [h7]) h8
  by_cases h9 : t≤(115/128 : ℝ)
  · exact cyclicDerivativeStrip9 t ht (by linarith only [h8]) h9
  by_cases h10 : t≤(59/64 : ℝ)
  · exact cyclicDerivativeStrip10 t ht (by linarith only [h9]) h10
  by_cases h11 : t≤(31/32 : ℝ)
  · exact cyclicDerivativeStrip11 t ht (by linarith only [h10]) h11
  by_cases h12 : t≤(17/16 : ℝ)
  · exact cyclicDerivativeStrip12 t ht (by linarith only [h11]) h12
  by_cases h13 : t≤(5/4 : ℝ)
  · exact cyclicDerivativeStrip13 t ht (by linarith only [h12]) h13
  by_cases h14 : t≤(23/16 : ℝ)
  · exact cyclicDerivativeStrip14 t ht (by linarith only [h13]) h14
  by_cases h15 : t≤(13/8 : ℝ)
  · exact cyclicDerivativeStrip15 t ht (by linarith only [h14]) h15
  exact cyclicDerivativeStrip16 t ht (by linarith only [h15]) ht.2

theorem cyclicConstant_derivative_upper_300_cellNoncyclic61d20To153d50 {q : ℝ} (hq : 1<q) (hU : q≤(153/50 : ℝ)) :
    cyclicConstant q≤(111387/100000 : ℝ) :=
  (HlawkaSchatten.MiddlePrimal.cyclicConstant_monotone_exponent hq hU).trans capAt300CellNoncyclic61d20To153d50

end HlawkaSchatten.DiagonalConstruction
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.Threshold
open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false

theorem stationary300_inputs_noncyclic61d20to153d50_by_row_floor {p κ : ℝ} {P : PairSignMatrix}
    {orders : Fin 3 → Fin 3 → Fin 3} {signs : Fin 3 → Fin 3 → Bool}
    (hL : (61/20 : ℝ)≤p) (hU : p≤(153/50 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ) → ℝ) 1)
    (hκ : κ≤cyclicConstant p) (failure : GlobalPairFailure p (cyclicConstant p) κ P)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000) (pairOrbitRow P) orders signs) :
    OrderedChart p (55517/50000 : ℝ) (2464893/1000000 : ℝ) (10899/15625 : ℝ) (pairOrbitRow P) orders signs ∧
    (∀ i : Fin 3, (27/1000:ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i)) ∧
    PairMinimumGradientContext p (cyclicConstant p) κ P ∧
    (⟨(40846220000000000000000/46856173994532848975379:ℚ), (55517/61034:ℚ)⟩ : RatInterval).Contains (κ/(2*cyclicConstant p-1)) ∧
    (⟨(50000/61387:ℚ), (25000/30517:ℚ)⟩ : RatInterval).Contains (1/(2*cyclicConstant p-1)) := by
  have hp : 1<p := by linarith only [hL]
  have wideL : (3:ℝ)≤p := (by norm_num : (3:ℝ)≤(61/20 : ℝ)).trans hL
  have wideU : p≤31/10 := hU.trans (by norm_num)
  have floor (i : Fin 3) : (27/1000 : ℝ) * lpNorm p (pair (pairOrbitRow P) i) ≤
      lpNorm p (pairOrbitRow P i) :=
    (mul_le_mul_of_nonneg_right (by norm_num) (lpNorm_nonneg p _)).trans
      (Hlawka290.bridge_stationary_row_floor wideL wideU failure ordered i)
  have scalar := affine_scalar_bandLower300Noncyclic61d20To153d50 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have kLower := kBound.le
  have fixed := orderedChart_for_certified_frame (d:=(10899/15625 : ℝ)) hp (hk.trans_le kLower).le kLower
    hq₀ hq₁ envelope (by norm_num) main ordered failure.negative
  rw [show (3:ℝ)*(821631/1000000 : ℝ)=(2464893/1000000 : ℝ) by norm_num] at fixed
  have hA : (2464893/1000000 : ℝ)<3 := by norm_num
  have context := pairMinimumGradientContext_of_chart hp hk (hk.trans_le kLower) hA fixed
    failure.negative failure.cost failure.minimum
  have sumEq := fixed.raw.sum
  rw [Fin.sum_univ_three] at sumEq
  have total : lpNorm p (pairOrbitTotal P)≤(821631/1000000 : ℝ)*
      (lpNorm p (pairOrbitRow P 0)+lpNorm p (pairOrbitRow P 1)+lpNorm p (pairOrbitRow P 2)) := by
    rw [sumEq,←pairOrbit_total_eq]
    linarith only [fixed.raw.total_cap]
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(153/50 : ℝ))≤(419015420007/400000000000 : ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(153/50 : ℝ)=(35050/829107 : ℝ) by norm_num]
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(419015420007/400000000000:ℚ)) (p:=(35050/829107:ℚ)) ⟨3, 2, 1⟩ ⟨419015420007, 400000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have κLower := pairOrbitMultiplier_lower_of_band (r:=(5419/2000 : ℝ)) (b:=(153/50 : ℝ))
    (by norm_num) (by linarith only [hL]) hU ordinary hk.le kLower hq₀.le
    comparison P failure.mass failure.cost total
  have upper := cyclicConstant_derivative_upper_300_cellNoncyclic61d20To153d50 hp hU
  have coeff := pair_minimum_stationary_factors hk kLower upper (by positivity) κLower hκ
  norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] at coeff ⊢
  exact ⟨fixed,floor,context,coeff.1,coeff.2⟩

end HlawkaSchatten.MiddlePrimal
end

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal
open HlawkaSchatten.Threshold

theorem solution {p κ : ℝ} {P : PairSignMatrix}
    {orders : Fin 3 → Fin 3 → Fin 3} {signs : Fin 3 → Fin 3 → Bool}
    (hL : (61/20 : ℝ)≤p) (hU : p≤(153/50 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ) → ℝ) 1)
    (hκ : κ≤cyclicConstant p) (failure : GlobalPairFailure p (cyclicConstant p) κ P)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000) (pairOrbitRow P) orders signs) :
    OrderedChart p (55517/50000 : ℝ) (2464893/1000000 : ℝ) (10899/15625 : ℝ) (pairOrbitRow P) orders signs ∧
    (∀ i : Fin 3, (27/1000:ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i)) ∧
    PairMinimumGradientContext p (cyclicConstant p) κ P ∧
    (⟨(40846220000000000000000/46856173994532848975379:ℚ), (55517/61034:ℚ)⟩ : RatInterval).Contains (κ/(2*cyclicConstant p-1)) ∧
    (⟨(50000/61387:ℚ), (25000/30517:ℚ)⟩ : RatInterval).Contains (1/(2*cyclicConstant p-1)) :=
  stationary300_inputs_noncyclic61d20to153d50_by_row_floor hL hU ordinary hκ failure ordered

#print axioms solution
