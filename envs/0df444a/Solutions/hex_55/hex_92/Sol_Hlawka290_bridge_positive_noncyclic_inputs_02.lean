-- Prove2me | solution 1 for Hlawka290.bridge_positive_noncyclic_inputs_02
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-05T02:17:53.988395+00:00
-- url     : https://prove2.me/submissions/77e55058-3dc5-451f-bdce-32d754baef11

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
    (22001/20000 : ℝ)<cyclicRatio (151/50 : ℝ) (86937/100000 : ℝ) ∧
    scalarEnvelope (151/50 : ℝ) (416757/500000 : ℝ)<cyclicRatio (151/50 : ℝ) (86937/100000 : ℝ) ∧
    (173761/250000 : ℝ)*(3:ℝ)^(1/(151/50 : ℝ))≤1 := by
  let v0 : ℝ := (151/50 : ℝ)
  have h0 : (⟨(151/50:ℚ), (151/50:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (151/50:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := (86937/100000 : ℝ)
  have h8 : (⟨(86937/100000:ℚ), (86937/100000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (86937/100000:ℚ)
  let v10 : ℝ := (13063/100000 : ℝ)
  have h10 : (⟨(13063/100000:ℚ), (13063/100000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (13063/100000:ℚ)
  let v12 : ℝ := (113063/100000 : ℝ)
  have h12 : (⟨(113063/100000:ℚ), (113063/100000:ℚ)⟩ : RatInterval).Contains v12 := by simpa [v12,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (113063/100000:ℚ)
  let v14 : ℝ := 1/v0
  have h14 : (⟨(50/151:ℚ), (50/151:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h0 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := (416757/500000 : ℝ)
  have h16 : (⟨(416757/500000:ℚ), (416757/500000:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (416757/500000:ℚ)
  let v18 : ℝ := v8 ^ v0
  have h18 : (⟨(3276182197691/5000000000000:ℚ), (1310472879077/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (86937/100000:ℚ) (6552364395382,6552364395385)) (right:=powerIntervalFromScaled (86937/100000:ℚ) (6552364395382,6552364395385)) h8 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 ^ v0
  have h20 : (⟨(21401767367/10000000000000:ℚ), (2140176737/1000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13063/100000:ℚ) (21401767367,21401767370)) (right:=powerIntervalFromScaled (13063/100000:ℚ) (21401767367,21401767370)) h10 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ v0
  have h22 : (⟨(81116758383201/10000000000000:ℚ), (20279189595801/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (81116758383201,81116758383204)) (right:=powerIntervalFromScaled (2:ℚ) (81116758383201,81116758383204)) h4 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v16 ^ v0
  have h24 : (⟨(5769749448919/10000000000000:ℚ), (2884874724461/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (416757/500000:ℚ) (5769749448919,5769749448922)) (right:=powerIntervalFromScaled (416757/500000:ℚ) (5769749448919,5769749448922)) h16 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v18 + v4
  have h26 : (⟨(13276182197691/5000000000000:ℚ), (5310472879077/2000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h18 h4) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v4 * v20
  have h28 : (⟨(21401767367/5000000000000:ℚ), (2140176737/500000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v28 + v22
  have h30 : (⟨(16231912383587/2000000000000:ℚ), (10144945239743/1250000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_add h28 h22) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v2 + v24
  have h32 : (⟨(15769749448919/10000000000000:ℚ), (7884874724461/5000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h2 h24) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 / v4
  have h34 : (⟨(7884874724459/10000000000000:ℚ), (7884874724461/10000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h32 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v26 ^ v14
  have h36 : (⟨(2763513043147/2000000000000:ℚ), (6908782607869/5000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13276182197691/5000000000000:ℚ) (13817565215735,13817565215738)) (right:=powerIntervalFromScaled (5310472879077/2000000000000:ℚ) (13817565215735,13817565215738)) h26 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v30 ^ v14
  have h38 : (⟨(80013975761/40000000000:ℚ), (10001746970127/5000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (16231912383587/2000000000000:ℚ) (20003493940250,20003493940253)) (right:=powerIntervalFromScaled (10144945239743/1250000000000:ℚ) (20003493940251,20003493940254)) h30 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v34 ^ v14
  have h40 : (⟨(9243279636481/10000000000000:ℚ), (1848655927297/2000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7884874724459/10000000000000:ℚ) (9243279636481,9243279636484)) (right:=powerIntervalFromScaled (7884874724461/10000000000000:ℚ) (9243279636482,9243279636485)) h34 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v36
  have h42 : (⟨(14476858714201/10000000000000:ℚ), (452401834819/312500000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v6 ^ v14
  have h44 : (⟨(14387560751037/10000000000000:ℚ), (44961127347/31250000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14387560751037,14387560751040)) (right:=powerIntervalFromScaled (3:ℚ) (14387560751037,14387560751040)) h6 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 * v12
  have h46 : (⟨(2033375976493/1250000000000:ℚ), (16267007811949/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h44 h12) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v46 / v6
  have h48 : (⟨(2711167968657/5000000000000:ℚ), (5422335937317/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v48 / v36
  have h50 : (⟨(3924234011313/10000000000000:ℚ), (3924234011317/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h48 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v4 - v42
  have h52 : (⟨(172598165181/312500000000:ℚ), (5523141285799/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 h42) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v2 - v40
  have h54 : (⟨(151344072703/2000000000000:ℚ), (756720363519/10000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h40) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v2 - v50
  have h56 : (⟨(6075765988683/10000000000000:ℚ), (6075765988687/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v56 / v52
  have h58 : (⟨(1100056231461/1000000000000:ℚ), (1375070289329/1250000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h52 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v2 - v16
  have h60 : (⟨(83243/500000:ℚ), (83243/500000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h16) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v4 * v54
  have h62 : (⟨(151344072703/1000000000000:ℚ), (756720363519/5000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h54) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v60 / v62
  have h64 : (⟨(1375062110343/1250000000000:ℚ), (11000496882803/10000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h60 h62 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h58Lo : (1100056231461/1000000000000 : ℝ)≤v58 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h58.1
  have h64Hi : v64≤(11000496882803/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h64.2
  have h44Hi : v44≤(44961127347/31250000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  rw [cyclicRatio_eq_normalized (by norm_num : (0:ℝ)<(86937/100000 : ℝ))]
  refine ⟨?_,?_,?_⟩
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86937/100000 : ℝ)|=(13063/100000 : ℝ) by norm_num, show |(2:ℝ)-(86937/100000 : ℝ)|=(113063/100000 : ℝ) by norm_num] using ((by norm_num : (22001/20000 : ℝ)<(1100056231461/1000000000000 : ℝ)).trans_le h58Lo)
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86937/100000 : ℝ)|=(13063/100000 : ℝ) by norm_num, show |(2:ℝ)-(86937/100000 : ℝ)|=(113063/100000 : ℝ) by norm_num] using (h64Hi.trans_lt ((by norm_num : (11000496882803/10000000000000 : ℝ)<(1100056231461/1000000000000 : ℝ)).trans_le h58Lo))
  · have H := mul_le_mul_of_nonneg_left h44Hi (by norm_num : (0:ℝ)≤(173761/250000 : ℝ))
    exact H.trans (by norm_num)
private theorem rateCell0 (p : ℝ) (ha : (151/50 : ℝ)≤p) (hb : p≤(303/100 : ℝ)) :
    0<affineScalarQ (151/50 : ℝ) (416757/500000 : ℝ) (0 : ℝ) p ∧ normalizedCyclicB p (86937/100000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (151/50 : ℝ) (416757/500000 : ℝ) (0 : ℝ) p)<1 ∧
    (0 : ℝ)≤scaledCyclicExponentRate p (86937/100000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (151/50 : ℝ) (416757/500000 : ℝ) (0 : ℝ) p) (0 : ℝ)≤scaledCyclicExponentRate p (86937/100000 : ℝ) := by
  have hpI : (⟨(151/50:ℚ), (303/100:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (86937/100000 : ℝ)
  have h6 : (⟨(86937/100000:ℚ), (86937/100000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (86937/100000:ℚ)
  let v8 : ℝ := (13063/100000 : ℝ)
  have h8 : (⟨(13063/100000:ℚ), (13063/100000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (13063/100000:ℚ)
  let v10 : ℝ := (113063/100000 : ℝ)
  have h10 : (⟨(113063/100000:ℚ), (113063/100000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (113063/100000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(100/303:ℚ), (50/151:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (416757/500000 : ℝ)
  have h14 : (⟨(416757/500000:ℚ), (416757/500000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (416757/500000:ℚ)
  let v16 : ℝ := (0 : ℝ)
  have h16 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v18 : ℝ := (50/151 : ℝ)
  have h18 : (⟨(50/151:ℚ), (50/151:ℚ)⟩ : RatInterval).Contains v18 := by simpa [v18,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (50/151:ℚ)
  let v20 : ℝ := v18 - v12
  have h20 : (⟨(0:ℚ), (50/45753:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v16 * v20
  have h22 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v14 - v22
  have h24 : (⟨(416757/500000:ℚ), (416757/500000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v6 ^ p
  have h26 : (⟨(6543198389003/10000000000000:ℚ), (1310472879077/2000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (86937/100000:ℚ) (6543198389003,6552364395385)) (right:=powerIntervalFromScaled (86937/100000:ℚ) (6543198389003,6552364395385)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v8 ^ p
  have h28 : (⟨(2621320243/1250000000000:ℚ), (2140176737/1000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13063/100000:ℚ) (20970561944,21401767370)) (right:=powerIntervalFromScaled (13063/100000:ℚ) (20970561944,21401767370)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v2 ^ p
  have h30 : (⟨(81116758383201/10000000000000:ℚ), (81680970056577/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (81116758383201,81680970056577)) (right:=powerIntervalFromScaled (2:ℚ) (81116758383201,81680970056577)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 ^ p
  have h32 : (⟨(2879626010211/5000000000000:ℚ), (2884874724461/5000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (416757/500000:ℚ) (5759252020422,5769749448922)) (right:=powerIntervalFromScaled (416757/500000:ℚ) (5759252020422,5769749448922)) h24 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v26 + v2
  have h34 : (⟨(26543198389003/10000000000000:ℚ), (5310472879077/2000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_add h26 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v2 * v28
  have h36 : (⟨(2621320243/625000000000:ℚ), (2140176737/500000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v36 + v30
  have h38 : (⟨(81158699507089/10000000000000:ℚ), (81723773591317/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h36 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v0 + v32
  have h40 : (⟨(7879626010211/5000000000000:ℚ), (7884874724461/5000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h32) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v40 / v2
  have h42 : (⟨(7879626010211/10000000000000:ℚ), (7884874724461/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h40 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v34 ^ v12
  have h44 : (⟨(6900627263983/5000000000000:ℚ), (6908782607869/5000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26543198389003/10000000000000:ℚ) (13801254527966,13815985599166)) (right:=powerIntervalFromScaled (5310472879077/2000000000000:ℚ) (13802827252304,13817565215738)) h34 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v38 ^ v12
  have h46 : (⟨(19957704462021/10000000000000:ℚ), (400988685783/200000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (81158699507089/10000000000000:ℚ) (19957704462021,20003423556086)) (right:=powerIntervalFromScaled (81723773591317/10000000000000:ℚ) (20003458357562,20049434289150)) h38 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v42 ^ v12
  have h48 : (⟨(1848248355629/2000000000000:ℚ), (902898477/976562500:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7879626010211/10000000000000:ℚ) (9241241778145,9243648743460)) (right:=powerIntervalFromScaled (7884874724461/10000000000000:ℚ) (9243279636482,9245680404480)) h42 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v46 / v44
  have h50 : (⟨(14443720113069/10000000000000:ℚ), (14527254930719/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v4 ^ v12
  have h52 : (⟨(7185148774113/5000000000000:ℚ), (44961127347/31250000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14370297548226,14387560751040)) (right:=powerIntervalFromScaled (3:ℚ) (14370297548226,14387560751040)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 * v10
  have h54 : (⟨(324949790339/200000000000:ℚ), (16267007811949/10000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h52 h10) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v4
  have h56 : (⟨(5415829838983/10000000000000:ℚ), (5422335937317/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v56 / v44
  have h58 : (⟨(391952544057/1000000000000:ℚ), (3928871774903/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v2 - v50
  have h60 : (⟨(5472745069281/10000000000000:ℚ), (5556279886931/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v0 - v48
  have h62 : (⟨(73664023/976562500:ℚ), (151751644371/2000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h48) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := Real.log v6
  have h64 : (⟨(-1399864675791/10000000000000:ℚ), (-139986467579/1000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_log_of_witnesses h6 ⟨86937, 50000, -1⟩ ⟨86937, 50000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := v26 * v64
  have h66 : (⟨(-458621173001/5000000000000:ℚ), (-183191845829/2000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := p * v66
  have h68 : (⟨(-2779244308387/10000000000000:ℚ), (-2766196872017/10000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h66) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v68 / v34
  have h70 : (⟨(-1047064587943/10000000000000:ℚ), (-1041789285061/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h68 h34 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := Real.log v34
  have h72 : (⟨(9761884406687/10000000000000:ℚ), (976533705169/1000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_log_of_witnesses h34 ⟨26543198389003, 20000000000000, 1⟩ ⟨5310472879077, 4000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v70 - v72
  have h74 : (⟨(-10812401639633/10000000000000:ℚ), (-2700918422937/2500000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h70 h72) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := Real.log v8
  have h76 : (⟨(-20353863794837/10000000000000:ℚ), (-5088465948709/2500000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_log_of_witnesses h8 ⟨13063, 12500, -3⟩ ⟨13063, 12500, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v28 * v76
  have h78 : (⟨(-21780432901/5000000000000:ℚ), (-853663923/200000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v2 * v78
  have h80 : (⟨(-21780432901/2500000000000:ℚ), (-853663923/100000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h78) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := Real.log v2
  have h82 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 * v82
  have h84 : (⟨(28112926184737/5000000000000:ℚ), (56616934100123/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v80 + v84
  have h86 : (⟨(5613873063787/1000000000000:ℚ), (56531567707823/10000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_add h80 h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := p * v86
  have h88 : (⟨(169538966526367/10000000000000:ℚ), (10705665634669/625000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h86) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := v88 / v38
  have h90 : (⟨(10372683435679/5000000000000:ℚ), (5276410637277/2500000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h88 h38 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := Real.log v38
  have h92 : (⟨(20938213980191/10000000000000:ℚ), (4201519705947/2000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_log_of_witnesses h38 ⟨81158699507089, 80000000000000, 3⟩ ⟨81723773591317, 80000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := v90 - v92
  have h94 : (⟨(-262231658377/10000000000000:ℚ), (167428568917/10000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h90 h92) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := Real.log v4
  have h96 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v96 + v74
  have h98 : (⟨(21715155881/1250000000000:ℚ), (91224597467/5000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_add h96 h74) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v58 * v98
  have h100 : (⟨(68090484737/10000000000000:ℚ), (71681949233/10000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h98) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v100 * v60
  have h102 : (⟨(1863209323/500000000000:ℚ), (19914248639/5000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h100 h60) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v0 - v58
  have h104 : (⟨(6071128225097/10000000000000:ℚ), (608047455943/1000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h58) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v104 * v50
  have h106 : (⟨(1753793537077/2000000000000:ℚ), (441663020123/500000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h50) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v94 - v74
  have h108 : (⟨(10541442033371/10000000000000:ℚ), (219596604171/200000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h94 h74) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v106 * v108
  have h110 : (⟨(4621878227399/5000000000000:ℚ), (2424692485173/2500000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h106 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v102 + v110
  have h112 : (⟨(4640510320629/5000000000000:ℚ), (973859843797/1000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_add h102 h110) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v60 * v60
  have h114 : (⟨(2995093859333/10000000000000:ℚ), (192951538637/625000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := v112 / v114
  have h116 : (⟨(30062667246717/10000000000000:ℚ), (8128792364573/2500000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h112 h114 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := Real.log v24
  have h118 : (⟨(-1821047802917/10000000000000:ℚ), (-455261950729/2500000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_log_of_witnesses h24 ⟨416757, 250000, -1⟩ ⟨416757, 250000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := v32 * v118
  have h120 : (⟨(-210139791147/2000000000000:ℚ), (-524393661911/5000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h32 h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p * v120
  have h122 : (⟨(-1591808917939/5000000000000:ℚ), (-1583668858971/5000000000000:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h120) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := p - v0
  have h124 : (⟨(101/50:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v24 ^ v124
  have h126 : (⟨(1727401105567/2500000000000:ℚ), (216318706439/312500000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (416757/500000:ℚ) (6909604422268,6922198606048)) (right:=powerIntervalFromScaled (416757/500000:ℚ) (6909604422268,6922198606048)) h24 h124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v16 * v126
  have h128 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v122 - v128
  have h130 : (⟨(-1591808917939/5000000000000:ℚ), (-1583668858971/5000000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h122 h128) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v2 * v42
  have h132 : (⟨(7879626010211/5000000000000:ℚ), (7884874724461/5000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h42) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := v130 / v132
  have h134 : (⟨(-2020157956579/10000000000000:ℚ), (-15691324711/78125000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h130 h132 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := Real.log v42
  have h136 : (⟨(-2383046508837/10000000000000:ℚ), (-2376387605351/10000000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_log_of_witnesses h42 ⟨7879626010211, 5000000000000, -1⟩ ⟨7884874724461, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v134 - v136
  have h138 : (⟨(89057412193/2500000000000:ℚ), (374556945829/10000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h134 h136) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v16 * v62
  have h140 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h62) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v0 - v24
  have h142 : (⟨(83243/500000:ℚ), (83243/500000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h24) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v48
  have h144 : (⟨(384634344669/2500000000000:ℚ), (1539276347821/10000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h48) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v144 * v138
  have h146 : (⟨(27403631501/5000000000000:ℚ), (57654664763/10000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h144 h138) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v140 + v146
  have h148 : (⟨(27403631501/5000000000000:ℚ), (57654664763/10000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_add h140 h146) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v62 * v62
  have h150 : (⟨(28449902609/5000000000000:ℚ), (14392850981/2500000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h62 h62) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v2 * v150
  have h152 : (⟨(28449902609/2500000000000:ℚ), (14392850981/1250000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h150) (by decide +kernel) (by decide +kernel)
  let v154 : ℝ := v148 / v152
  have h154 : (⟨(4759938030549/10000000000000:ℚ), (633291543597/1250000000000:ℚ)⟩ : RatInterval).Contains v154 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h148 h152 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h24Lo : (416757/500000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  have h50Hi : v50≤(14527254930719/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h50.2
  have h48Hi : v48≤(902898477/976562500 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h116Lo : (30062667246717/10000000000000 : ℝ)≤v116 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h116.1
  have h154Hi : v154≤(633291543597/1250000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h154.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86937/100000 : ℝ)|=(13063/100000 : ℝ) by norm_num, show |(2:ℝ)-(86937/100000 : ℝ)|=(113063/100000 : ℝ) by norm_num, show (1:ℝ)/(151/50 : ℝ)=(50/151 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(416757/500000 : ℝ)).trans_le h24Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86937/100000 : ℝ)|=(13063/100000 : ℝ) by norm_num, show |(2:ℝ)-(86937/100000 : ℝ)|=(113063/100000 : ℝ) by norm_num, show (1:ℝ)/(151/50 : ℝ)=(50/151 : ℝ) by norm_num] using (h50Hi.trans_lt (by norm_num : (14527254930719/10000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86937/100000 : ℝ)|=(13063/100000 : ℝ) by norm_num, show |(2:ℝ)-(86937/100000 : ℝ)|=(113063/100000 : ℝ) by norm_num, show (1:ℝ)/(151/50 : ℝ)=(50/151 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (902898477/976562500 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86937/100000 : ℝ)|=(13063/100000 : ℝ) by norm_num, show |(2:ℝ)-(86937/100000 : ℝ)|=(113063/100000 : ℝ) by norm_num, show (1:ℝ)/(151/50 : ℝ)=(50/151 : ℝ) by norm_num] using ((by norm_num : (0 : ℝ)≤(30062667246717/10000000000000 : ℝ)).trans h116Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86937/100000 : ℝ)|=(13063/100000 : ℝ) by norm_num, show |(2:ℝ)-(86937/100000 : ℝ)|=(113063/100000 : ℝ) by norm_num, show (1:ℝ)/(151/50 : ℝ)=(50/151 : ℝ) by norm_num] using (h154Hi.trans ((by norm_num : (633291543597/1250000000000 : ℝ)≤(30062667246717/10000000000000 : ℝ)).trans h116Lo))
theorem affine_scalar_bandLower300Noncyclic151d50To303d100 (p : ℝ) (ha : (151/50 : ℝ)≤p) (hb : p≤(303/100 : ℝ)) :
    1<affineFrameK (151/50 : ℝ) (22001/20000 : ℝ) (0 : ℝ) p ∧ affineFrameK (151/50 : ℝ) (22001/20000 : ℝ) (0 : ℝ) p<cyclicConstant p ∧
    0<affineScalarQ (151/50 : ℝ) (416757/500000 : ℝ) (0 : ℝ) p ∧ affineScalarQ (151/50 : ℝ) (416757/500000 : ℝ) (0 : ℝ) p<1 ∧ scalarEnvelope p (affineScalarQ (151/50 : ℝ) (416757/500000 : ℝ) (0 : ℝ) p)<cyclicConstant p ∧
    (173761/250000 : ℝ)*(3:ℝ)^(1/p)≤1 := by
  have hRates : ∀ x ∈ Icc (151/50 : ℝ) (303/100 : ℝ),
      0<affineScalarQ (151/50 : ℝ) (416757/500000 : ℝ) (0 : ℝ) x ∧
      normalizedCyclicB x (86937/100000 : ℝ)<2 ∧
      scalarEnvelopeRoot x (affineScalarQ (151/50 : ℝ) (416757/500000 : ℝ) (0 : ℝ) x)<1 ∧
      (0 : ℝ)≤scaledCyclicExponentRate x (86937/100000 : ℝ) ∧
      scaledEnvelopeExponentRate x (affineScalarQ (151/50 : ℝ) (416757/500000 : ℝ) (0 : ℝ) x) (0 : ℝ)≤
        scaledCyclicExponentRate x (86937/100000 : ℝ) := by
    intro x hx
    exact rateCell0 x hx.1 hx.2
  obtain ⟨hK,hE⟩ := affine_frame_scalar_bounds_of_rates (by norm_num) (by norm_num) (by norm_num)
    ⟨ha,hb⟩ anchorFacts.1 anchorFacts.2.1 hRates
  have hInv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<(151/50 : ℝ)) ha
  have hChange := sub_nonneg.mpr hInv
  have hQ := (hRates p ⟨ha,hb⟩).1
  have hPow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) hInv
  refine ⟨?_,hK,hQ,?_,hE,?_⟩
  · unfold affineFrameK
    linarith only [hChange]
  · unfold affineScalarQ
    linarith only [hChange]
  · exact (mul_le_mul_of_nonneg_left hPow (by norm_num : (0:ℝ)≤(173761/250000 : ℝ))).trans anchorFacts.2.2

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten.Threshold

namespace HlawkaSchatten.DiagonalConstruction

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private theorem cyclicSlopeBound0 (t : ℝ) (htI : (⟨(1/2:ℚ), (11/16:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(-2609219360379/10000000000000:ℚ), (-4105250627/625000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (303/100 : ℝ) (22071/20000 : ℝ) t) := by
  let p : ℝ := (303/100 : ℝ)
  have hpI : (⟨(303/100:ℚ), (303/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(303/100 : ℝ) := by norm_num
  let v0 : ℝ := (22071/20000 : ℝ)
  have h0 : (⟨(22071/20000:ℚ), (22071/20000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (22071/20000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/303:ℚ), (100/303:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(5/16:ℚ), (1/2:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(5/16:ℚ), (1/2:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(612137685991/5000000000000:ℚ), (321318912613/1000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/2:ℚ) (1224275371982,1224275371985)) (right:=powerIntervalFromScaled (11/16:ℚ) (3213189126127,3213189126130)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(10612137685991/5000000000000:ℚ), (2321318912613/1000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(12819339055337/10000000000000:ℚ), (6601985437139/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (10612137685991/5000000000000:ℚ) (12819339055337,12819339055340)) (right:=powerIntervalFromScaled (2321318912613/1000000000000:ℚ) (13203970874275,13203970874278)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(7367761761/250000000000:ℚ), (244855074397/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/16:ℚ) (294710470440,294710470443)) (right:=powerIntervalFromScaled (1/2:ℚ) (1224275371982,1224275371985)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(7367761761/125000000000:ℚ), (244855074397/1000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(40840485028287/5000000000000:ℚ), (81680970056577/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) (right:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(41135195498727/5000000000000:ℚ), (84129520800547/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20047516578773/10000000000000:ℚ), (10097956783467/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41135195498727/5000000000000:ℚ) (20047516578773,20047516578776)) (right:=powerIntervalFromScaled (84129520800547/10000000000000:ℚ) (20195913566931,20195913566934)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(7185148774113/5000000000000:ℚ), (14370297548229/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) (right:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(22071/10000:ℚ), (22071/10000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(12071/10000:ℚ), (12071/10000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(203/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(1224275371983/5000000000000:ℚ), (4673729638007/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/2:ℚ) (2448550743966,2448550743969)) (right:=powerIntervalFromScaled (11/16:ℚ) (4673729638004,4673729638007)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(16556450594181/10000000000000:ℚ), (1758046071683/1000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12819339055337/10000000000000:ℚ) (16556450594181,16556450594184)) (right:=powerIntervalFromScaled (6601985437139/5000000000000:ℚ) (17580460716827,17580460716830)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(696384123091/5000000000000:ℚ), (705726389153/2500000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(-1/2:ℚ), (-5/16:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (1/2 : ℝ)
  have h46 : (⟨(1/2:ℚ), (1/2:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/2:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(1224275371983/5000000000000:ℚ), (2448550743969/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/2:ℚ) (2448550743966,2448550743969)) (right:=powerIntervalFromScaled (1/2:ℚ) (2448550743966,2448550743969)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v52 : ℝ := v50 - v48
  have h52 : (⟨(-2448550743969/10000000000000:ℚ), (-1224275371983/5000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h48) (by decide +kernel) (by decide +kernel)
  have h52SignedLo : signedNormPower p (-1/2 : ℝ)=v52 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v52,v48,v36,v46,v2,v50]
  have h52Lo : (-2448550743969/10000000000000 : ℝ)≤v52 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h52.1
  let v58 : ℝ := (5/16 : ℝ)
  have h58 : (⟨(5/16:ℚ), (5/16:ℚ)⟩ : RatInterval).Contains v58 := by simpa [v58,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5/16:ℚ)
  let v60 : ℝ := v58 ^ v36
  have h60 : (⟨(94307350541/1000000000000:ℚ), (943073505413/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/16:ℚ) (943073505410,943073505413)) (right:=powerIntervalFromScaled (5/16:ℚ) (943073505410,943073505413)) h58 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v50 - v60
  have h62 : (⟨(-943073505413/10000000000000:ℚ), (-94307350541/1000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h60) (by decide +kernel) (by decide +kernel)
  have h62SignedHi : signedNormPower p (-5/16 : ℝ)=v62 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v62,v60,v36,v58,v2,v50]
  have h62Hi : v62≤(-94307350541/1000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h62.2
  have h44Lo : (-1/2 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(-5/16 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v70 : ℝ := signedNormPower p v44
  have h70 : (⟨(-2448550743969/10000000000000:ℚ), (-94307350541/1000000000000:ℚ)⟩ : RatInterval).Contains v70 := by
    have hl := h52Lo.trans_eq h52SignedLo.symm
    have hu := h62SignedHi.trans_le h62Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v72 : ℝ := v4 * v70
  have h72 : (⟨(-2448550743969/5000000000000:ℚ), (-94307350541/500000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v28 ^ v36
  have h74 : (⟨(41037696950727/10000000000000:ℚ), (41656704719867/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (20047516578773/10000000000000:ℚ) (41037696950727,41037696950730)) (right:=powerIntervalFromScaled (10097956783467/5000000000000:ℚ) (41656704719864,41656704719867)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v72 / v74
  have h76 : (⟨(-47732712621/400000000000:ℚ), (-452783537129/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h72 h74 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v34 * v42
  have h78 : (⟨(840605274983/5000000000000:ℚ), (3407529297387/10000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v0 * v76
  have h80 : (⟨(-1316885875323/10000000000000:ℚ), (-249834636199/5000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h76) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(545219955591/2500000000000:ℚ), (472441517271/1000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 / v6
  have h84 : (⟨(2395049591371/5000000000000:ℚ), (4790099182743/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v82 - v84
  have h86 : (⟨(-2609219360379/10000000000000:ℚ), (-4105250627/625000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h82 h84) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v58,v60,v62,v70,v72,v74,v76,v78,v80,v82,v84,v86,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h86

private theorem cyclicDeficitBound0 (t : ℝ) (htI : (⟨(11/16:ℚ), (11/16:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(4083259967/400000000000:ℚ), (25520374797/2500000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (303/100 : ℝ) (22071/20000 : ℝ) t) := by
  let p : ℝ := (303/100 : ℝ)
  have hpI : (⟨(303/100:ℚ), (303/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(303/100 : ℝ) := by norm_num
  let v0 : ℝ := (22071/20000 : ℝ)
  have h0 : (⟨(22071/20000:ℚ), (22071/20000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (22071/20000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/303:ℚ), (100/303:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(5/16:ℚ), (5/16:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(5/16:ℚ), (5/16:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(3213189126127/10000000000000:ℚ), (321318912613/1000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11/16:ℚ) (3213189126127,3213189126130)) (right:=powerIntervalFromScaled (11/16:ℚ) (3213189126127,3213189126130)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(23213189126127/10000000000000:ℚ), (2321318912613/1000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(6601985437137/5000000000000:ℚ), (6601985437139/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (23213189126127/10000000000000:ℚ) (13203970874274,13203970874277)) (right:=powerIntervalFromScaled (2321318912613/1000000000000:ℚ) (13203970874275,13203970874278)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(7367761761/250000000000:ℚ), (294710470443/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/16:ℚ) (294710470440,294710470443)) (right:=powerIntervalFromScaled (5/16:ℚ) (294710470440,294710470443)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(7367761761/125000000000:ℚ), (294710470443/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(40840485028287/5000000000000:ℚ), (81680970056577/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) (right:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(41135195498727/5000000000000:ℚ), (82270390997463/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20047516578773/10000000000000:ℚ), (2505939572347/1250000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41135195498727/5000000000000:ℚ) (20047516578773,20047516578776)) (right:=powerIntervalFromScaled (82270390997463/10000000000000:ℚ) (20047516578773,20047516578776)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(7185148774113/5000000000000:ℚ), (14370297548229/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) (right:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(22071/10000:ℚ), (22071/10000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(12071/10000:ℚ), (12071/10000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(498078538823/312500000000:ℚ), (15938513242341/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(2765429615063/1250000000000:ℚ), (22123436920509/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-6184923678173/10000000000000:ℚ), (-6184923678163/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(21/16:ℚ), (21/16:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(9430507766023/5000000000000:ℚ), (18861015532051/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(1571751294337/2500000000000:ℚ), (6287005177351/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(4083259967/400000000000:ℚ), (25520374797/2500000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip0 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (1/2 : ℝ)≤t) (hhi : t≤(11/16 : ℝ)) : cyclicRatio (303/100 : ℝ) t≤(22071/20000 : ℝ) := by
  have hp : 1<(303/100 : ℝ) := by norm_num
  have hi : t∈Set.Icc (1/2 : ℝ) (11/16 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound0 (11/16 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (4083259967/400000000000 : ℝ)≤cyclicLineDeficit (303/100 : ℝ) (22071/20000 : ℝ) (11/16 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_right hp (by norm_num : 0<(1/2 : ℝ)) hi
  · intro u hu
    have bound := cyclicSlopeBound0 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have sign : cyclicLineSlope (303/100 : ℝ) (22071/20000 : ℝ) u≤(-4105250627/625000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.2
    linarith only [sign]
  · linarith only [value]

private theorem cyclicSlopeBound1 (t : ℝ) (htI : (⟨(11/16:ℚ), (25/32:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(-1468667882427/10000000000000:ℚ), (-121436911113/10000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (303/100 : ℝ) (22071/20000 : ℝ) t) := by
  let p : ℝ := (303/100 : ℝ)
  have hpI : (⟨(303/100:ℚ), (303/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(303/100 : ℝ) := by norm_num
  let v0 : ℝ := (22071/20000 : ℝ)
  have h0 : (⟨(22071/20000:ℚ), (22071/20000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (22071/20000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/303:ℚ), (100/303:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(7/32:ℚ), (5/16:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(7/32:ℚ), (5/16:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(3213189126127/10000000000000:ℚ), (4733188405253/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11/16:ℚ) (3213189126127,3213189126130)) (right:=powerIntervalFromScaled (25/32:ℚ) (4733188405250,4733188405253)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(23213189126127/10000000000000:ℚ), (24733188405253/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(6601985437137/5000000000000:ℚ), (13483275686583/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (23213189126127/10000000000000:ℚ) (13203970874274,13203970874277)) (right:=powerIntervalFromScaled (24733188405253/10000000000000:ℚ) (13483275686580,13483275686583)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(50004907847/5000000000000:ℚ), (294710470443/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7/32:ℚ) (100009815694,100009815697)) (right:=powerIntervalFromScaled (5/16:ℚ) (294710470440,294710470443)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(50004907847/2500000000000:ℚ), (294710470443/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(40840485028287/5000000000000:ℚ), (81680970056577/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) (right:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(40940494843981/5000000000000:ℚ), (82270390997463/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20016150396469/10000000000000:ℚ), (2505939572347/1250000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (40940494843981/5000000000000:ℚ) (20016150396469,20016150396472)) (right:=powerIntervalFromScaled (82270390997463/10000000000000:ℚ) (20047516578773,20047516578776)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(7185148774113/5000000000000:ℚ), (14370297548229/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) (right:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(22071/10000:ℚ), (22071/10000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(12071/10000:ℚ), (12071/10000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(203/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(1168432409501/2500000000000:ℚ), (1514620289681/2500000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11/16:ℚ) (4673729638004,4673729638007)) (right:=powerIntervalFromScaled (25/32:ℚ) (6058481158721,6058481158724)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(17580460716817/10000000000000:ℚ), (4585901263941/2500000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6601985437137/5000000000000:ℚ) (17580460716817,17580460716820)) (right:=powerIntervalFromScaled (13483275686583/10000000000000:ℚ) (18343605055761,18343605055764)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(509575912019/2000000000000:ℚ), (689228940733/2000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(-5/16:ℚ), (-7/32:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (5/16 : ℝ)
  have h46 : (⟨(5/16:ℚ), (5/16:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5/16:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(94307350541/1000000000000:ℚ), (943073505413/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/16:ℚ) (943073505410,943073505413)) (right:=powerIntervalFromScaled (5/16:ℚ) (943073505410,943073505413)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v52 : ℝ := v50 - v48
  have h52 : (⟨(-943073505413/10000000000000:ℚ), (-94307350541/1000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h48) (by decide +kernel) (by decide +kernel)
  have h52SignedLo : signedNormPower p (-5/16 : ℝ)=v52 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v52,v48,v36,v46,v2,v50]
  have h52Lo : (-943073505413/10000000000000 : ℝ)≤v52 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h52.1
  let v58 : ℝ := (7/32 : ℝ)
  have h58 : (⟨(7/32:ℚ), (7/32:ℚ)⟩ : RatInterval).Contains v58 := by simpa [v58,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (7/32:ℚ)
  let v60 : ℝ := v58 ^ v36
  have h60 : (⟨(228593864447/5000000000000:ℚ), (457187728897/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7/32:ℚ) (457187728894,457187728897)) (right:=powerIntervalFromScaled (7/32:ℚ) (457187728894,457187728897)) h58 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v50 - v60
  have h62 : (⟨(-457187728897/10000000000000:ℚ), (-228593864447/5000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h60) (by decide +kernel) (by decide +kernel)
  have h62SignedHi : signedNormPower p (-7/32 : ℝ)=v62 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v62,v60,v36,v58,v2,v50]
  have h62Hi : v62≤(-228593864447/5000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h62.2
  have h44Lo : (-5/16 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(-7/32 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v70 : ℝ := signedNormPower p v44
  have h70 : (⟨(-943073505413/10000000000000:ℚ), (-228593864447/5000000000000:ℚ)⟩ : RatInterval).Contains v70 := by
    have hl := h52Lo.trans_eq h52SignedLo.symm
    have hu := h62SignedHi.trans_le h62Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v72 : ℝ := v4 * v70
  have h72 : (⟨(-943073505413/5000000000000:ℚ), (-228593864447/2500000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v28 ^ v36
  have h74 : (⟨(1636298450323/400000000000:ℚ), (41037696950743/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (20016150396469/10000000000000:ℚ) (40907461258075,40907461258078)) (right:=powerIntervalFromScaled (2505939572347/1250000000000:ℚ) (41037696950740,41037696950743)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v72 / v74
  have h76 : (⟨(-461076525607/10000000000000:ℚ), (-222813541141/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h72 h74 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v34 * v42
  have h78 : (⟨(307554541699/1000000000000:ℚ), (831968254359/2000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v0 * v76
  have h80 : (⟨(-254410499917/5000000000000:ℚ), (-122942941663/5000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h76) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(830357825079/2500000000000:ℚ), (4668662271629/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 / v6
  have h84 : (⟨(2395049591371/5000000000000:ℚ), (4790099182743/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v82 - v84
  have h86 : (⟨(-1468667882427/10000000000000:ℚ), (-121436911113/10000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h82 h84) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v58,v60,v62,v70,v72,v74,v76,v78,v80,v82,v84,v86,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h86

private theorem cyclicDeficitBound1 (t : ℝ) (htI : (⟨(25/32:ℚ), (25/32:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(24772690207/10000000000000:ℚ), (24772690221/10000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (303/100 : ℝ) (22071/20000 : ℝ) t) := by
  let p : ℝ := (303/100 : ℝ)
  have hpI : (⟨(303/100:ℚ), (303/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(303/100 : ℝ) := by norm_num
  let v0 : ℝ := (22071/20000 : ℝ)
  have h0 : (⟨(22071/20000:ℚ), (22071/20000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (22071/20000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/303:ℚ), (100/303:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(7/32:ℚ), (7/32:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(7/32:ℚ), (7/32:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(18932753621/40000000000:ℚ), (4733188405253/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25/32:ℚ) (4733188405250,4733188405253)) (right:=powerIntervalFromScaled (25/32:ℚ) (4733188405250,4733188405253)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(98932753621/40000000000:ℚ), (24733188405253/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(13483275686579/10000000000000:ℚ), (13483275686583/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (98932753621/40000000000:ℚ) (13483275686579,13483275686582)) (right:=powerIntervalFromScaled (24733188405253/10000000000000:ℚ) (13483275686580,13483275686583)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(50004907847/5000000000000:ℚ), (100009815697/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7/32:ℚ) (100009815694,100009815697)) (right:=powerIntervalFromScaled (7/32:ℚ) (100009815694,100009815697)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(50004907847/2500000000000:ℚ), (100009815697/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(40840485028287/5000000000000:ℚ), (81680970056577/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) (right:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(40940494843981/5000000000000:ℚ), (81880989687971/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20016150396469/10000000000000:ℚ), (20016150396473/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (40940494843981/5000000000000:ℚ) (20016150396469,20016150396472)) (right:=powerIntervalFromScaled (81880989687971/10000000000000:ℚ) (20016150396470,20016150396473)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(7185148774113/5000000000000:ℚ), (14370297548229/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) (right:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(22071/10000:ℚ), (22071/10000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(12071/10000:ℚ), (12071/10000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(16275662081269/10000000000000:ℚ), (651026483251/400000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(22088822770023/10000000000000:ℚ), (5522205692507/2500000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-5813160688759/10000000000000:ℚ), (-1453290172187/2500000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(39/32:ℚ), (39/32:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(175138001369/100000000000:ℚ), (3502760027381/2000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(2918966689483/5000000000000:ℚ), (5837933378969/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(24772690207/10000000000000:ℚ), (24772690221/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip1 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (11/16 : ℝ)≤t) (hhi : t≤(25/32 : ℝ)) : cyclicRatio (303/100 : ℝ) t≤(22071/20000 : ℝ) := by
  have hp : 1<(303/100 : ℝ) := by norm_num
  have hi : t∈Set.Icc (11/16 : ℝ) (25/32 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound1 (25/32 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (24772690207/10000000000000 : ℝ)≤cyclicLineDeficit (303/100 : ℝ) (22071/20000 : ℝ) (25/32 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_right hp (by norm_num : 0<(11/16 : ℝ)) hi
  · intro u hu
    have bound := cyclicSlopeBound1 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have sign : cyclicLineSlope (303/100 : ℝ) (22071/20000 : ℝ) u≤(-121436911113/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.2
    linarith only [sign]
  · linarith only [value]

private theorem cyclicSlopeBound2 (t : ℝ) (htI : (⟨(25/32:ℚ), (53/64:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(-747890849691/10000000000000:ℚ), (-11167410669/2000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (303/100 : ℝ) (22071/20000 : ℝ) t) := by
  let p : ℝ := (303/100 : ℝ)
  have hpI : (⟨(303/100:ℚ), (303/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(303/100 : ℝ) := by norm_num
  let v0 : ℝ := (22071/20000 : ℝ)
  have h0 : (⟨(22071/20000:ℚ), (22071/20000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (22071/20000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/303:ℚ), (100/303:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(11/64:ℚ), (7/32:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(11/64:ℚ), (7/32:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(18932753621/40000000000:ℚ), (1129433224937/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25/32:ℚ) (4733188405250,4733188405253)) (right:=powerIntervalFromScaled (53/64:ℚ) (5647166124682,5647166124685)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(98932753621/40000000000:ℚ), (5129433224937/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(13483275686579/10000000000000:ℚ), (13645721288887/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (98932753621/40000000000:ℚ) (13483275686579,13483275686582)) (right:=powerIntervalFromScaled (5129433224937/2000000000000:ℚ) (13645721288884,13645721288887)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(24080445603/5000000000000:ℚ), (100009815697/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11/64:ℚ) (48160891206,48160891209)) (right:=powerIntervalFromScaled (7/32:ℚ) (100009815694,100009815697)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(24080445603/2500000000000:ℚ), (100009815697/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(40840485028287/5000000000000:ℚ), (81680970056577/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) (right:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(40888645919493/5000000000000:ℚ), (81880989687971/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20007780715061/10000000000000:ℚ), (20016150396473/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (40888645919493/5000000000000:ℚ) (20007780715061,20007780715064)) (right:=powerIntervalFromScaled (81880989687971/10000000000000:ℚ) (20016150396470,20016150396473)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(7185148774113/5000000000000:ℚ), (14370297548229/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) (right:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(22071/10000:ℚ), (22071/10000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(12071/10000:ℚ), (12071/10000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(203/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(6058481158721/10000000000000:ℚ), (3409609735659/5000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25/32:ℚ) (6058481158721,6058481158724)) (right:=powerIntervalFromScaled (53/64:ℚ) (6819219471315,6819219471318)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(73374420223/40000000000:ℚ), (9397512077863/5000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13483275686579/10000000000000:ℚ) (18343605055750,18343605055753)) (right:=powerIntervalFromScaled (13645721288887/10000000000000:ℚ) (18795024155723,18795024155726)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(3223449519683/10000000000000:ℚ), (3717491436713/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(-7/32:ℚ), (-11/64:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (7/32 : ℝ)
  have h46 : (⟨(7/32:ℚ), (7/32:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (7/32:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(228593864447/5000000000000:ℚ), (457187728897/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7/32:ℚ) (457187728894,457187728897)) (right:=powerIntervalFromScaled (7/32:ℚ) (457187728894,457187728897)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v52 : ℝ := v50 - v48
  have h52 : (⟨(-457187728897/10000000000000:ℚ), (-228593864447/5000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h48) (by decide +kernel) (by decide +kernel)
  have h52SignedLo : signedNormPower p (-7/32 : ℝ)=v52 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v52,v48,v36,v46,v2,v50]
  have h52Lo : (-457187728897/10000000000000 : ℝ)≤v52 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h52.1
  let v58 : ℝ := (11/64 : ℝ)
  have h58 : (⟨(11/64:ℚ), (11/64:ℚ)⟩ : RatInterval).Contains v58 := by simpa [v58,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11/64:ℚ)
  let v60 : ℝ := v58 ^ v36
  have h60 : (⟨(280208821571/10000000000000:ℚ), (140104410787/5000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11/64:ℚ) (280208821571,280208821574)) (right:=powerIntervalFromScaled (11/64:ℚ) (280208821571,280208821574)) h58 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v50 - v60
  have h62 : (⟨(-140104410787/5000000000000:ℚ), (-280208821571/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h60) (by decide +kernel) (by decide +kernel)
  have h62SignedHi : signedNormPower p (-11/64 : ℝ)=v62 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v62,v60,v36,v58,v2,v50]
  have h62Hi : v62≤(-280208821571/10000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h62.2
  have h44Lo : (-7/32 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(-11/64 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v70 : ℝ := signedNormPower p v44
  have h70 : (⟨(-457187728897/10000000000000:ℚ), (-280208821571/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := by
    have hl := h52Lo.trans_eq h52SignedLo.symm
    have hu := h62SignedHi.trans_le h62Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v72 : ℝ := v4 * v70
  have h72 : (⟨(-457187728897/5000000000000:ℚ), (-280208821571/5000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v28 ^ v36
  have h74 : (⟨(8174548992073/2000000000000:ℚ), (8181492251619/2000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (20007780715061/10000000000000:ℚ) (40872744960365,40872744960368)) (right:=powerIntervalFromScaled (20016150396473/10000000000000:ℚ) (40907461258092,40907461258095)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v72 / v74
  have h76 : (⟨(-13982047491/625000000000:ℚ), (-34249109203/2500000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h72 h74 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v34 * v42
  have h78 : (⟨(3891025915209/10000000000000:ℚ), (4487383913257/10000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v0 * v76
  have h80 : (⟨(-12343910807/500000000000:ℚ), (-151182417843/10000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h76) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(1010552083263/2500000000000:ℚ), (4734262129397/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 / v6
  have h84 : (⟨(2395049591371/5000000000000:ℚ), (4790099182743/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v82 - v84
  have h86 : (⟨(-747890849691/10000000000000:ℚ), (-11167410669/2000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h82 h84) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v58,v60,v62,v70,v72,v74,v76,v78,v80,v82,v84,v86,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h86

private theorem cyclicDeficitBound2 (t : ℝ) (htI : (⟨(53/64:ℚ), (53/64:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(1390309869/2500000000000:ℚ), (86894367/156250000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (303/100 : ℝ) (22071/20000 : ℝ) t) := by
  let p : ℝ := (303/100 : ℝ)
  have hpI : (⟨(303/100:ℚ), (303/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(303/100 : ℝ) := by norm_num
  let v0 : ℝ := (22071/20000 : ℝ)
  have h0 : (⟨(22071/20000:ℚ), (22071/20000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (22071/20000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/303:ℚ), (100/303:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(11/64:ℚ), (11/64:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(11/64:ℚ), (11/64:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(2823583062341/5000000000000:ℚ), (1129433224937/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (53/64:ℚ) (5647166124682,5647166124685)) (right:=powerIntervalFromScaled (53/64:ℚ) (5647166124682,5647166124685)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(12823583062341/5000000000000:ℚ), (5129433224937/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(3411430322221/2500000000000:ℚ), (13645721288887/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12823583062341/5000000000000:ℚ) (13645721288884,13645721288887)) (right:=powerIntervalFromScaled (5129433224937/2000000000000:ℚ) (13645721288884,13645721288887)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(24080445603/5000000000000:ℚ), (48160891209/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11/64:ℚ) (48160891206,48160891209)) (right:=powerIntervalFromScaled (11/64:ℚ) (48160891206,48160891209)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(24080445603/2500000000000:ℚ), (48160891209/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(40840485028287/5000000000000:ℚ), (81680970056577/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) (right:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(40888645919493/5000000000000:ℚ), (16355458367799/2000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20007780715061/10000000000000:ℚ), (4001556143013/2000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (40888645919493/5000000000000:ℚ) (20007780715061,20007780715064)) (right:=powerIntervalFromScaled (16355458367799/2000000000000:ℚ) (20007780715062,20007780715065)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(7185148774113/5000000000000:ℚ), (14370297548229/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) (right:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(22071/10000:ℚ), (22071/10000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(12071/10000:ℚ), (12071/10000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(16471750167811/10000000000000:ℚ), (2058968770977/1250000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(4415917281621/2000000000000:ℚ), (2207958640811/1000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-5607836240299/10000000000000:ℚ), (-5607836240289/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(75/64:ℚ), (75/64:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(16840192439327/10000000000000:ℚ), (16840192439331/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(224535899191/400000000000:ℚ), (5613397479777/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(1390309869/2500000000000:ℚ), (86894367/156250000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip2 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (25/32 : ℝ)≤t) (hhi : t≤(53/64 : ℝ)) : cyclicRatio (303/100 : ℝ) t≤(22071/20000 : ℝ) := by
  have hp : 1<(303/100 : ℝ) := by norm_num
  have hi : t∈Set.Icc (25/32 : ℝ) (53/64 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound2 (53/64 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (1390309869/2500000000000 : ℝ)≤cyclicLineDeficit (303/100 : ℝ) (22071/20000 : ℝ) (53/64 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_right hp (by norm_num : 0<(25/32 : ℝ)) hi
  · intro u hu
    have bound := cyclicSlopeBound2 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have sign : cyclicLineSlope (303/100 : ℝ) (22071/20000 : ℝ) u≤(-11167410669/2000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.2
    linarith only [sign]
  · linarith only [value]

private theorem cyclicSlopeBound3 (t : ℝ) (htI : (⟨(53/64:ℚ), (109/128:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(-354232078673/10000000000000:ℚ), (-3850361979/10000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (303/100 : ℝ) (22071/20000 : ℝ) t) := by
  let p : ℝ := (303/100 : ℝ)
  have hpI : (⟨(303/100:ℚ), (303/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(303/100 : ℝ) := by norm_num
  let v0 : ℝ := (22071/20000 : ℝ)
  have h0 : (⟨(22071/20000:ℚ), (22071/20000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (22071/20000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/303:ℚ), (100/303:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(19/128:ℚ), (11/64:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(19/128:ℚ), (11/64:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(2823583062341/5000000000000:ℚ), (6145483836123/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (53/64:ℚ) (5647166124682,5647166124685)) (right:=powerIntervalFromScaled (109/128:ℚ) (6145483836120,6145483836123)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(12823583062341/5000000000000:ℚ), (26145483836123/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(3411430322221/2500000000000:ℚ), (13732660416623/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12823583062341/5000000000000:ℚ) (13645721288884,13645721288887)) (right:=powerIntervalFromScaled (26145483836123/10000000000000:ℚ) (13732660416620,13732660416623)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(7721776221/2500000000000:ℚ), (48160891209/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (19/128:ℚ) (30887104884,30887104887)) (right:=powerIntervalFromScaled (11/64:ℚ) (48160891206,48160891209)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(7721776221/1250000000000:ℚ), (48160891209/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(40840485028287/5000000000000:ℚ), (81680970056577/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) (right:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(40871372133171/5000000000000:ℚ), (16355458367799/2000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(10002495362761/5000000000000:ℚ), (4001556143013/2000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (40871372133171/5000000000000:ℚ) (20004990725522,20004990725525)) (right:=powerIntervalFromScaled (16355458367799/2000000000000:ℚ) (20007780715062,20007780715065)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(7185148774113/5000000000000:ℚ), (14370297548229/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) (right:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(22071/10000:ℚ), (22071/10000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(12071/10000:ℚ), (12071/10000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(203/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(1363843894263/2000000000000:ℚ), (22552234261/31250000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (53/64:ℚ) (6819219471315,6819219471318)) (right:=powerIntervalFromScaled (109/128:ℚ) (7216714963517,7216714963520)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(9397512077857/5000000000000:ℚ), (9519453275231/5000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3411430322221/2500000000000:ℚ) (18795024155714,18795024155717)) (right:=powerIntervalFromScaled (13732660416623/10000000000000:ℚ) (19038906550459,19038906550462)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(3581728526919/10000000000000:ℚ), (3839694433873/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(-11/64:ℚ), (-19/128:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (11/64 : ℝ)
  have h46 : (⟨(11/64:ℚ), (11/64:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11/64:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(280208821571/10000000000000:ℚ), (140104410787/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11/64:ℚ) (280208821571,280208821574)) (right:=powerIntervalFromScaled (11/64:ℚ) (280208821571,280208821574)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v52 : ℝ := v50 - v48
  have h52 : (⟨(-140104410787/5000000000000:ℚ), (-280208821571/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h48) (by decide +kernel) (by decide +kernel)
  have h52SignedLo : signedNormPower p (-11/64 : ℝ)=v52 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v52,v48,v36,v46,v2,v50]
  have h52Lo : (-140104410787/5000000000000 : ℝ)≤v52 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h52.1
  let v58 : ℝ := (19/128 : ℝ)
  have h58 : (⟨(19/128:ℚ), (19/128:ℚ)⟩ : RatInterval).Contains v58 := by simpa [v58,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (19/128:ℚ)
  let v60 : ℝ := v58 ^ v36
  have h60 : (⟨(208081548699/10000000000000:ℚ), (104040774351/5000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (19/128:ℚ) (208081548699,208081548702)) (right:=powerIntervalFromScaled (19/128:ℚ) (208081548699,208081548702)) h58 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v50 - v60
  have h62 : (⟨(-104040774351/5000000000000:ℚ), (-208081548699/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h60) (by decide +kernel) (by decide +kernel)
  have h62SignedHi : signedNormPower p (-19/128 : ℝ)=v62 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v62,v60,v36,v58,v2,v50]
  have h62Hi : v62≤(-208081548699/10000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h62.2
  have h44Lo : (-11/64 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(-19/128 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v70 : ℝ := signedNormPower p v44
  have h70 : (⟨(-140104410787/5000000000000:ℚ), (-208081548699/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := by
    have hl := h52Lo.trans_eq h52SignedLo.symm
    have hu := h62SignedHi.trans_le h62Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v72 : ℝ := v4 * v70
  have h72 : (⟨(-140104410787/2500000000000:ℚ), (-208081548699/5000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v28 ^ v36
  have h74 : (⟨(20430587893759/5000000000000:ℚ), (8174548992077/2000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (10002495362761/5000000000000:ℚ) (40861175787518,40861175787521)) (right:=powerIntervalFromScaled (4001556143013/2000000000000:ℚ) (40872744960382,40872744960385)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v72 / v74
  have h76 : (⟨(-1714395243/125000000000:ℚ), (-101819219091/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h72 h74 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v34 * v42
  have h78 : (⟨(4323504504843/10000000000000:ℚ), (4634895151129/10000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v0 * v76
  have h80 : (⟨(-75676834817/5000000000000:ℚ), (-112362599227/10000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h76) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(443586710407/1000000000000:ℚ), (4786248820763/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 / v6
  have h84 : (⟨(2395049591371/5000000000000:ℚ), (4790099182743/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v82 - v84
  have h86 : (⟨(-354232078673/10000000000000:ℚ), (-3850361979/10000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h82 h84) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v58,v60,v62,v70,v72,v74,v76,v78,v80,v82,v84,v86,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h86

private theorem cyclicDeficitBound3 (t : ℝ) (htI : (⟨(109/128:ℚ), (109/128:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(1316403927/10000000000000:ℚ), (1316403939/10000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (303/100 : ℝ) (22071/20000 : ℝ) t) := by
  let p : ℝ := (303/100 : ℝ)
  have hpI : (⟨(303/100:ℚ), (303/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(303/100 : ℝ) := by norm_num
  let v0 : ℝ := (22071/20000 : ℝ)
  have h0 : (⟨(22071/20000:ℚ), (22071/20000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (22071/20000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/303:ℚ), (100/303:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(19/128:ℚ), (19/128:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(19/128:ℚ), (19/128:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(153637095903/250000000000:ℚ), (6145483836123/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (109/128:ℚ) (6145483836120,6145483836123)) (right:=powerIntervalFromScaled (109/128:ℚ) (6145483836120,6145483836123)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(653637095903/250000000000:ℚ), (26145483836123/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(686633020831/500000000000:ℚ), (13732660416623/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (653637095903/250000000000:ℚ) (13732660416620,13732660416623)) (right:=powerIntervalFromScaled (26145483836123/10000000000000:ℚ) (13732660416620,13732660416623)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(7721776221/2500000000000:ℚ), (30887104887/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (19/128:ℚ) (30887104884,30887104887)) (right:=powerIntervalFromScaled (19/128:ℚ) (30887104884,30887104887)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(7721776221/1250000000000:ℚ), (30887104887/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(40840485028287/5000000000000:ℚ), (81680970056577/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) (right:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(40871372133171/5000000000000:ℚ), (81742744266351/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(10002495362761/5000000000000:ℚ), (10002495362763/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (40871372133171/5000000000000:ℚ) (20004990725522,20004990725525)) (right:=powerIntervalFromScaled (81742744266351/10000000000000:ℚ) (20004990725523,20004990725526)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(7185148774113/5000000000000:ℚ), (14370297548229/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) (right:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(22071/10000:ℚ), (22071/10000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(12071/10000:ℚ), (12071/10000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(8288347194451/5000000000000:ℚ), (8288347194453/5000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(22076507515149/10000000000000:ℚ), (4415301503031/2000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-5499813126253/10000000000000:ℚ), (-5499813126243/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(147/128:ℚ), (147/128:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(825169429527/500000000000:ℚ), (3300677718109/2000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(275056476509/500000000000:ℚ), (2750564765091/5000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(1316403927/10000000000000:ℚ), (1316403939/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip3 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (53/64 : ℝ)≤t) (hhi : t≤(109/128 : ℝ)) : cyclicRatio (303/100 : ℝ) t≤(22071/20000 : ℝ) := by
  have hp : 1<(303/100 : ℝ) := by norm_num
  have hi : t∈Set.Icc (53/64 : ℝ) (109/128 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound3 (109/128 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (1316403927/10000000000000 : ℝ)≤cyclicLineDeficit (303/100 : ℝ) (22071/20000 : ℝ) (109/128 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_right hp (by norm_num : 0<(53/64 : ℝ)) hi
  · intro u hu
    have bound := cyclicSlopeBound3 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have sign : cyclicLineSlope (303/100 : ℝ) (22071/20000 : ℝ) u≤(-3850361979/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.2
    linarith only [sign]
  · linarith only [value]

private theorem cyclicSlopeBound4 (t : ℝ) (htI : (⟨(109/128:ℚ), (439/512:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(-126069705771/10000000000000:ℚ), (-19018865333/5000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (303/100 : ℝ) (22071/20000 : ℝ) t) := by
  let p : ℝ := (303/100 : ℝ)
  have hpI : (⟨(303/100:ℚ), (303/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(303/100 : ℝ) := by norm_num
  let v0 : ℝ := (22071/20000 : ℝ)
  have h0 : (⟨(22071/20000:ℚ), (22071/20000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (22071/20000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/303:ℚ), (100/303:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(73/512:ℚ), (19/128:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(73/512:ℚ), (19/128:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(153637095903/250000000000:ℚ), (1254901129629/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (109/128:ℚ) (6145483836120,6145483836123)) (right:=powerIntervalFromScaled (439/512:ℚ) (6274505648142,6274505648145)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(653637095903/250000000000:ℚ), (5254901129629/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(686633020831/500000000000:ℚ), (3438747260203/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (653637095903/250000000000:ℚ) (13732660416620,13732660416623)) (right:=powerIntervalFromScaled (5254901129629/2000000000000:ℚ) (13754989040809,13754989040812)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(13669426329/5000000000000:ℚ), (30887104887/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (73/512:ℚ) (27338852658,27338852661)) (right:=powerIntervalFromScaled (19/128:ℚ) (30887104884,30887104887)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(13669426329/2500000000000:ℚ), (30887104887/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(40840485028287/5000000000000:ℚ), (81680970056577/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) (right:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(8173564776189/1000000000000:ℚ), (81742744266351/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(200044175289/100000000000:ℚ), (10002495362763/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8173564776189/1000000000000:ℚ) (20004417528900,20004417528903)) (right:=powerIntervalFromScaled (81742744266351/10000000000000:ℚ) (20004990725523,20004990725526)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(7185148774113/5000000000000:ℚ), (14370297548229/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) (right:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(22071/10000:ℚ), (22071/10000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(12071/10000:ℚ), (12071/10000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(203/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(7216714963517/10000000000000:ℚ), (7317874468907/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (109/128:ℚ) (7216714963517,7216714963520)) (right:=powerIntervalFromScaled (439/512:ℚ) (7317874468904,7317874468907)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(19038906550451/10000000000000:ℚ), (382036009919/200000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (686633020831/500000000000:ℚ) (19038906550451,19038906550454)) (right:=powerIntervalFromScaled (3438747260203/2500000000000:ℚ) (19101800495947,19101800495950)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(3778028654967/10000000000000:ℚ), (3843642201571/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(-19/128:ℚ), (-73/512:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (19/128 : ℝ)
  have h46 : (⟨(19/128:ℚ), (19/128:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (19/128:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(208081548699/10000000000000:ℚ), (104040774351/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (19/128:ℚ) (208081548699,208081548702)) (right:=powerIntervalFromScaled (19/128:ℚ) (208081548699,208081548702)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v52 : ℝ := v50 - v48
  have h52 : (⟨(-104040774351/5000000000000:ℚ), (-208081548699/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h48) (by decide +kernel) (by decide +kernel)
  have h52SignedLo : signedNormPower p (-19/128 : ℝ)=v52 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v52,v48,v36,v46,v2,v50]
  have h52Lo : (-104040774351/5000000000000 : ℝ)≤v52 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h52.1
  let v58 : ℝ := (73/512 : ℝ)
  have h58 : (⟨(73/512:ℚ), (73/512:ℚ)⟩ : RatInterval).Contains v58 := by simpa [v58,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (73/512:ℚ)
  let v60 : ℝ := v58 ^ v36
  have h60 : (⟨(191746473447/10000000000000:ℚ), (3834929469/200000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (73/512:ℚ) (191746473447,191746473450)) (right:=powerIntervalFromScaled (73/512:ℚ) (191746473447,191746473450)) h58 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v50 - v60
  have h62 : (⟨(-3834929469/200000000000:ℚ), (-191746473447/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h60) (by decide +kernel) (by decide +kernel)
  have h62SignedHi : signedNormPower p (-73/512 : ℝ)=v62 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v62,v60,v36,v58,v2,v50]
  have h62Hi : v62≤(-191746473447/10000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h62.2
  have h44Lo : (-19/128 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(-73/512 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v70 : ℝ := signedNormPower p v44
  have h70 : (⟨(-104040774351/5000000000000:ℚ), (-191746473447/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := by
    have hl := h52Lo.trans_eq h52SignedLo.symm
    have hu := h62SignedHi.trans_le h62Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v72 : ℝ := v4 * v70
  have h72 : (⟨(-104040774351/2500000000000:ℚ), (-191746473447/5000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v28 ^ v36
  have h74 : (⟨(40858799134633/10000000000000:ℚ), (40861175787537/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (200044175289/100000000000:ℚ) (40858799134633,40858799134636)) (right:=powerIntervalFromScaled (10002495362763/5000000000000:ℚ) (40861175787534,40861175787537)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v72 / v74
  have h76 : (⟨(-101853971781/10000000000000:ℚ), (-93852646063/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h72 h74 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v34 * v42
  have h78 : (⟨(456045838941/1000000000000:ℚ), (4639660501517/10000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v0 * v76
  have h80 : (⟨(-112400950559/10000000000000:ℚ), (-51785543781/5000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h76) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(1166007369243/2500000000000:ℚ), (1188015363019/2500000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 / v6
  have h84 : (⟨(2395049591371/5000000000000:ℚ), (4790099182743/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v82 - v84
  have h86 : (⟨(-126069705771/10000000000000:ℚ), (-19018865333/5000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h82 h84) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v58,v60,v62,v70,v72,v74,v76,v78,v80,v82,v84,v86,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h86

private theorem cyclicDeficitBound4 (t : ℝ) (htI : (⟨(439/512:ℚ), (439/512:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(834849917/10000000000000:ℚ), (834849931/10000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (303/100 : ℝ) (22071/20000 : ℝ) t) := by
  let p : ℝ := (303/100 : ℝ)
  have hpI : (⟨(303/100:ℚ), (303/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(303/100 : ℝ) := by norm_num
  let v0 : ℝ := (22071/20000 : ℝ)
  have h0 : (⟨(22071/20000:ℚ), (22071/20000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (22071/20000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/303:ℚ), (100/303:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(73/512:ℚ), (73/512:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(73/512:ℚ), (73/512:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(3137252824071/5000000000000:ℚ), (1254901129629/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (439/512:ℚ) (6274505648142,6274505648145)) (right:=powerIntervalFromScaled (439/512:ℚ) (6274505648142,6274505648145)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(13137252824071/5000000000000:ℚ), (5254901129629/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(1719373630101/1250000000000:ℚ), (3438747260203/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13137252824071/5000000000000:ℚ) (13754989040808,13754989040811)) (right:=powerIntervalFromScaled (5254901129629/2000000000000:ℚ) (13754989040809,13754989040812)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(13669426329/5000000000000:ℚ), (27338852661/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (73/512:ℚ) (27338852658,27338852661)) (right:=powerIntervalFromScaled (73/512:ℚ) (27338852658,27338852661)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(13669426329/2500000000000:ℚ), (27338852661/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(40840485028287/5000000000000:ℚ), (81680970056577/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) (right:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(8173564776189/1000000000000:ℚ), (81735647761899/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(200044175289/100000000000:ℚ), (2500552191113/1250000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8173564776189/1000000000000:ℚ) (20004417528900,20004417528903)) (right:=powerIntervalFromScaled (81735647761899/10000000000000:ℚ) (20004417528901,20004417528904)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(7185148774113/5000000000000:ℚ), (14370297548229/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) (right:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(22071/10000:ℚ), (22071/10000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(12071/10000:ℚ), (12071/10000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(16603647271159/10000000000000:ℚ), (3320729454233/2000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(22075874964017/10000000000000:ℚ), (22075874964023/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-85503557701/156250000000:ℚ), (-1368056923213/2500000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(585/512:ℚ), (585/512:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(2052398453543/1250000000000:ℚ), (4104796907087/2500000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(5473062542781/10000000000000:ℚ), (5473062542783/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(834849917/10000000000000:ℚ), (834849931/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip4 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (109/128 : ℝ)≤t) (hhi : t≤(439/512 : ℝ)) : cyclicRatio (303/100 : ℝ) t≤(22071/20000 : ℝ) := by
  have hp : 1<(303/100 : ℝ) := by norm_num
  have hi : t∈Set.Icc (109/128 : ℝ) (439/512 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound4 (439/512 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (834849917/10000000000000 : ℝ)≤cyclicLineDeficit (303/100 : ℝ) (22071/20000 : ℝ) (439/512 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_right hp (by norm_num : 0<(109/128 : ℝ)) hi
  · intro u hu
    have bound := cyclicSlopeBound4 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have sign : cyclicLineSlope (303/100 : ℝ) (22071/20000 : ℝ) u≤(-19018865333/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.2
    linarith only [sign]
  · linarith only [value]

private theorem cyclicSlopeBound5 (t : ℝ) (htI : (⟨(439/512:ℚ), (221/256:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(-42979224263/5000000000000:ℚ), (112242521/500000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (303/100 : ℝ) (22071/20000 : ℝ) t) := by
  let p : ℝ := (303/100 : ℝ)
  have hpI : (⟨(303/100:ℚ), (303/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(303/100 : ℝ) := by norm_num
  let v0 : ℝ := (22071/20000 : ℝ)
  have h0 : (⟨(22071/20000:ℚ), (22071/20000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (22071/20000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/303:ℚ), (100/303:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(35/256:ℚ), (73/512:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(35/256:ℚ), (73/512:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(3137252824071/5000000000000:ℚ), (3202664889669/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (439/512:ℚ) (6274505648142,6274505648145)) (right:=powerIntervalFromScaled (221/256:ℚ) (6405329779335,6405329779338)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(13137252824071/5000000000000:ℚ), (13202664889669/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(1719373630101/1250000000000:ℚ), (6888777348179/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13137252824071/5000000000000:ℚ) (13754989040808,13754989040811)) (right:=powerIntervalFromScaled (13202664889669/5000000000000:ℚ) (13777554696355,13777554696358)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(752331249/312500000000:ℚ), (27338852661/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (35/256:ℚ) (24074599968,24074599971)) (right:=powerIntervalFromScaled (73/512:ℚ) (27338852658,27338852661)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(752331249/156250000000:ℚ), (27338852661/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(40840485028287/5000000000000:ℚ), (81680970056577/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) (right:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(8172911925651/1000000000000:ℚ), (81735647761899/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(10001945090537/5000000000000:ℚ), (2500552191113/1250000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8172911925651/1000000000000:ℚ) (20003890181074,20003890181077)) (right:=powerIntervalFromScaled (81735647761899/10000000000000:ℚ) (20004417528901,20004417528904)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(7185148774113/5000000000000:ℚ), (14370297548229/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) (right:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(22071/10000:ℚ), (22071/10000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(12071/10000:ℚ), (12071/10000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(203/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(914734308613/1250000000000:ℚ), (463734282667/625000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (439/512:ℚ) (7317874468904,7317874468907)) (right:=powerIntervalFromScaled (221/256:ℚ) (7419748522669,7419748522672)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(298465632749/156250000000:ℚ), (19165469026467/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1719373630101/1250000000000:ℚ) (19101800495936,19101800495939)) (right:=powerIntervalFromScaled (6888777348179/5000000000000:ℚ) (19165469026464,19165469026467)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(3818260048213/10000000000000:ℚ), (1942159464039/5000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(-73/512:ℚ), (-35/256:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (73/512 : ℝ)
  have h46 : (⟨(73/512:ℚ), (73/512:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (73/512:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(191746473447/10000000000000:ℚ), (3834929469/200000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (73/512:ℚ) (191746473447,191746473450)) (right:=powerIntervalFromScaled (73/512:ℚ) (191746473447,191746473450)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v52 : ℝ := v50 - v48
  have h52 : (⟨(-3834929469/200000000000:ℚ), (-191746473447/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h48) (by decide +kernel) (by decide +kernel)
  have h52SignedLo : signedNormPower p (-73/512 : ℝ)=v52 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v52,v48,v36,v46,v2,v50]
  have h52Lo : (-3834929469/200000000000 : ℝ)≤v52 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h52.1
  let v58 : ℝ := (35/256 : ℝ)
  have h58 : (⟨(35/256:ℚ), (35/256:ℚ)⟩ : RatInterval).Contains v58 := by simpa [v58,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (35/256:ℚ)
  let v60 : ℝ := v58 ^ v36
  have h60 : (⟨(176088502629/10000000000000:ℚ), (22011062829/1250000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (35/256:ℚ) (176088502629,176088502632)) (right:=powerIntervalFromScaled (35/256:ℚ) (176088502629,176088502632)) h58 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v50 - v60
  have h62 : (⟨(-22011062829/1250000000000:ℚ), (-176088502629/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h60) (by decide +kernel) (by decide +kernel)
  have h62SignedHi : signedNormPower p (-35/256 : ℝ)=v62 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v62,v60,v36,v58,v2,v50]
  have h62Hi : v62≤(-176088502629/10000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h62.2
  have h44Lo : (-73/512 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(-35/256 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v70 : ℝ := signedNormPower p v44
  have h70 : (⟨(-3834929469/200000000000:ℚ), (-176088502629/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := by
    have hl := h52Lo.trans_eq h52SignedLo.symm
    have hu := h62SignedHi.trans_le h62Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v72 : ℝ := v4 * v70
  have h72 : (⟨(-3834929469/100000000000:ℚ), (-176088502629/5000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v28 ^ v36
  have h74 : (⟨(2042830632359/500000000000:ℚ), (40858799134653/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (10001945090537/5000000000000:ℚ) (40856612647180,40856612647183)) (right:=powerIntervalFromScaled (2500552191113/1250000000000:ℚ) (40858799134650,40858799134653)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v72 / v74
  have h76 : (⟨(-46931564079/5000000000000:ℚ), (-86193674977/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h72 h74 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v34 * v42
  have h78 : (⟨(4609021704197/10000000000000:ℚ), (4688761378083/10000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v0 * v76
  have h80 : (⟨(-103582655079/10000000000000:ℚ), (-4755951501/500000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h76) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(4704140734217/10000000000000:ℚ), (2396172016581/5000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 / v6
  have h84 : (⟨(2395049591371/5000000000000:ℚ), (4790099182743/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v82 - v84
  have h86 : (⟨(-42979224263/5000000000000:ℚ), (112242521/500000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h82 h84) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v58,v60,v62,v70,v72,v74,v76,v78,v80,v82,v84,v86,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h86

private theorem cyclicDeficitBound5 (t : ℝ) (htI : (⟨(881/1024:ℚ), (881/1024:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(170570779/2500000000000:ℚ), (85285391/1250000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (303/100 : ℝ) (22071/20000 : ℝ) t) := by
  let p : ℝ := (303/100 : ℝ)
  have hpI : (⟨(303/100:ℚ), (303/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(303/100 : ℝ) := by norm_num
  let v0 : ℝ := (22071/20000 : ℝ)
  have h0 : (⟨(22071/20000:ℚ), (22071/20000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (22071/20000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/303:ℚ), (100/303:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(143/1024:ℚ), (143/1024:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(143/1024:ℚ), (143/1024:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(1267938326189/2000000000000:ℚ), (1584922907737/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (881/1024:ℚ) (6339691630945,6339691630948)) (right:=powerIntervalFromScaled (881/1024:ℚ) (6339691630945,6339691630948)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(5267938326189/2000000000000:ℚ), (6584922907737/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(688312112897/500000000000:ℚ), (13766242257943/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5267938326189/2000000000000:ℚ) (13766242257940,13766242257943)) (right:=powerIntervalFromScaled (6584922907737/2500000000000:ℚ) (13766242257940,13766242257943)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(1604498599/625000000000:ℚ), (25671977587/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (143/1024:ℚ) (25671977584,25671977587)) (right:=powerIntervalFromScaled (143/1024:ℚ) (25671977584,25671977587)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(1604498599/312500000000:ℚ), (25671977587/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(40840485028287/5000000000000:ℚ), (81680970056577/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) (right:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(40866157005871/5000000000000:ℚ), (81732314011751/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20004148244773/10000000000000:ℚ), (20004148244777/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (40866157005871/5000000000000:ℚ) (20004148244773,20004148244776)) (right:=powerIntervalFromScaled (81732314011751/10000000000000:ℚ) (20004148244774,20004148244777)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(7185148774113/5000000000000:ℚ), (14370297548229/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) (right:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(22071/10000:ℚ), (22071/10000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(12071/10000:ℚ), (12071/10000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(16617231029559/10000000000000:ℚ), (16617231029563/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(22075577795519/10000000000000:ℚ), (5518894448881/2500000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-1091669353193/2000000000000:ℚ), (-1364586691489/2500000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(1167/1024:ℚ), (1167/1024:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(3275417429449/2000000000000:ℚ), (65508348589/40000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(5459029049081/10000000000000:ℚ), (1364757262271/2500000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(170570779/2500000000000:ℚ), (85285391/1250000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip5 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (439/512 : ℝ)≤t) (hhi : t≤(221/256 : ℝ)) : cyclicRatio (303/100 : ℝ) t≤(22071/20000 : ℝ) := by
  have hp : 1<(303/100 : ℝ) := by norm_num
  have hi : t∈Set.Icc (439/512 : ℝ) (221/256 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound5 (881/1024 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (170570779/2500000000000 : ℝ)≤cyclicLineDeficit (303/100 : ℝ) (22071/20000 : ℝ) (881/1024 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_midpoint hp (by norm_num : 0<(439/512 : ℝ)) hi
    (L:=(42979224263/5000000000000 : ℝ)) (by norm_num)
  · intro u hu
    have bound := cyclicSlopeBound5 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have lo : (-42979224263/5000000000000 : ℝ)≤cyclicLineSlope (303/100 : ℝ) (22071/20000 : ℝ) u := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.1
    have hi : cyclicLineSlope (303/100 : ℝ) (22071/20000 : ℝ) u≤(112242521/500000000000 : ℝ) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.2
    exact abs_le.mpr ⟨by linarith only [lo],by linarith only [hi]⟩
  · rw [show ((439/512 : ℝ)+(221/256 : ℝ))/2=(881/1024 : ℝ) by norm_num]
    linarith only [value]

private theorem cyclicSlopeBound6 (t : ℝ) (htI : (⟨(221/256:ℚ), (445/512:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(-45544526199/10000000000000:ℚ), (5353531269/1250000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (303/100 : ℝ) (22071/20000 : ℝ) t) := by
  let p : ℝ := (303/100 : ℝ)
  have hpI : (⟨(303/100:ℚ), (303/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(303/100 : ℝ) := by norm_num
  let v0 : ℝ := (22071/20000 : ℝ)
  have h0 : (⟨(22071/20000:ℚ), (22071/20000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (22071/20000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/303:ℚ), (100/303:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(67/512:ℚ), (35/256:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(67/512:ℚ), (35/256:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(1281065955867/2000000000000:ℚ), (204311528657/312500000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (221/256:ℚ) (6405329779335,6405329779338)) (right:=powerIntervalFromScaled (445/512:ℚ) (6537968917021,6537968917024)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(5281065955867/2000000000000:ℚ), (829311528657/312500000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(6888777348177/5000000000000:ℚ), (13800357080187/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5281065955867/2000000000000:ℚ) (13777554696354,13777554696357)) (right:=powerIntervalFromScaled (829311528657/312500000000:ℚ) (13800357080184,13800357080187)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(5270583269/2500000000000:ℚ), (24074599971/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (67/512:ℚ) (21082333076,21082333079)) (right:=powerIntervalFromScaled (35/256:ℚ) (24074599968,24074599971)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(5270583269/1250000000000:ℚ), (24074599971/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(40840485028287/5000000000000:ℚ), (81680970056577/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) (right:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(40861567361363/5000000000000:ℚ), (81729119256519/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20003406748411/10000000000000:ℚ), (10001945090539/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (40861567361363/5000000000000:ℚ) (20003406748411,20003406748414)) (right:=powerIntervalFromScaled (81729119256519/10000000000000:ℚ) (20003890181075,20003890181078)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(7185148774113/5000000000000:ℚ), (14370297548229/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) (right:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(22071/10000:ℚ), (22071/10000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(12071/10000:ℚ), (12071/10000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(203/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(7419748522669/10000000000000:ℚ), (7522337270823/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (221/256:ℚ) (7419748522669,7419748522672)) (right:=powerIntervalFromScaled (445/512:ℚ) (7522337270820,7522337270823)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(19165469026453/10000000000000:ℚ), (4807478669363/2500000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6888777348177/5000000000000:ℚ) (19165469026453,19165469026456)) (right:=powerIntervalFromScaled (13800357080187/10000000000000:ℚ) (19229914677449,19229914677452)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(1929220344219/5000000000000:ℚ), (98123573971/250000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(-35/256:ℚ), (-67/512:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (35/256 : ℝ)
  have h46 : (⟨(35/256:ℚ), (35/256:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (35/256:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(176088502629/10000000000000:ℚ), (22011062829/1250000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (35/256:ℚ) (176088502629,176088502632)) (right:=powerIntervalFromScaled (35/256:ℚ) (176088502629,176088502632)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v52 : ℝ := v50 - v48
  have h52 : (⟨(-22011062829/1250000000000:ℚ), (-176088502629/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h48) (by decide +kernel) (by decide +kernel)
  have h52SignedLo : signedNormPower p (-35/256 : ℝ)=v52 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v52,v48,v36,v46,v2,v50]
  have h52Lo : (-22011062829/1250000000000 : ℝ)≤v52 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h52.1
  let v58 : ℝ := (67/512 : ℝ)
  have h58 : (⟨(67/512:ℚ), (67/512:ℚ)⟩ : RatInterval).Contains v58 := by simpa [v58,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (67/512:ℚ)
  let v60 : ℝ := v58 ^ v36
  have h60 : (⟨(32221356823/2000000000000:ℚ), (80553392059/5000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (67/512:ℚ) (161106784115,161106784118)) (right:=powerIntervalFromScaled (67/512:ℚ) (161106784115,161106784118)) h58 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v50 - v60
  have h62 : (⟨(-80553392059/5000000000000:ℚ), (-32221356823/2000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h60) (by decide +kernel) (by decide +kernel)
  have h62SignedHi : signedNormPower p (-67/512 : ℝ)=v62 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v62,v60,v36,v58,v2,v50]
  have h62Hi : v62≤(-32221356823/2000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h62.2
  have h44Lo : (-35/256 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(-67/512 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v70 : ℝ := signedNormPower p v44
  have h70 : (⟨(-22011062829/1250000000000:ℚ), (-32221356823/2000000000000:ℚ)⟩ : RatInterval).Contains v70 := by
    have hl := h52Lo.trans_eq h52SignedLo.symm
    have hu := h62SignedHi.trans_le h62Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v72 : ℝ := v4 * v70
  have h72 : (⟨(-22011062829/625000000000:ℚ), (-32221356823/1000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v28 ^ v36
  have h74 : (⟨(40854608292759/10000000000000:ℚ), (40856612647199/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (20003406748411/10000000000000:ℚ) (40854608292759,40854608292762)) (right:=powerIntervalFromScaled (10001945090539/5000000000000:ℚ) (40856612647196,40856612647199)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v72 / v74
  have h76 : (⟨(-21550629169/2500000000000:ℚ), (-78864484193/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h72 h74 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v34 * v42
  have h78 : (⟨(4657523755013/10000000000000:ℚ), (296112415351/625000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v0 * v76
  have h80 : (⟨(-47564393639/5000000000000:ℚ), (-87030901531/10000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h76) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(148267333017/312500000000:ℚ), (2416463716447/5000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 / v6
  have h84 : (⟨(2395049591371/5000000000000:ℚ), (4790099182743/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v82 - v84
  have h86 : (⟨(-45544526199/10000000000000:ℚ), (5353531269/1250000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h82 h84) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v58,v60,v62,v70,v72,v74,v76,v78,v80,v82,v84,v86,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h86

private theorem cyclicDeficitBound6 (t : ℝ) (htI : (⟨(887/1024:ℚ), (887/1024:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(277340259/5000000000000:ℚ), (554680531/10000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (303/100 : ℝ) (22071/20000 : ℝ) t) := by
  let p : ℝ := (303/100 : ℝ)
  have hpI : (⟨(303/100:ℚ), (303/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(303/100 : ℝ) := by norm_num
  let v0 : ℝ := (22071/20000 : ℝ)
  have h0 : (⟨(22071/20000:ℚ), (22071/20000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (22071/20000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/303:ℚ), (100/303:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(137/1024:ℚ), (137/1024:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(137/1024:ℚ), (137/1024:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(1617855419827/2500000000000:ℚ), (6471421679311/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (887/1024:ℚ) (6471421679308,6471421679311)) (right:=powerIntervalFromScaled (887/1024:ℚ) (6471421679308,6471421679311)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(6617855419827/2500000000000:ℚ), (26471421679311/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(13788926317279/10000000000000:ℚ), (13788926317283/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6617855419827/2500000000000:ℚ) (13788926317279,13788926317282)) (right:=powerIntervalFromScaled (26471421679311/10000000000000:ℚ) (13788926317280,13788926317283)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(4403363/1953125000:ℚ), (22545218563/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (137/1024:ℚ) (22545218560,22545218563)) (right:=powerIntervalFromScaled (137/1024:ℚ) (22545218560,22545218563)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(4403363/976562500:ℚ), (22545218563/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(40840485028287/5000000000000:ℚ), (81680970056577/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) (right:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(40863030246847/5000000000000:ℚ), (81726060493703/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(10001821548071/5000000000000:ℚ), (10001821548073/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (40863030246847/5000000000000:ℚ) (20003643096142,20003643096145)) (right:=powerIntervalFromScaled (81726060493703/10000000000000:ℚ) (20003643096143,20003643096146)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(7185148774113/5000000000000:ℚ), (14370297548229/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) (right:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(22071/10000:ℚ), (22071/10000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(12071/10000:ℚ), (12071/10000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(16644612957587/10000000000000:ℚ), (16644612957593/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(22075020338747/10000000000000:ℚ), (344922192793/156250000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-1086081476233/2000000000000:ℚ), (-2715203690577/5000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(1161/1024:ℚ), (1161/1024:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(16292886185049/10000000000000:ℚ), (16292886185053/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(5430962061683/10000000000000:ℚ), (1086192412337/2000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(277340259/5000000000000:ℚ), (554680531/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip6 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (221/256 : ℝ)≤t) (hhi : t≤(445/512 : ℝ)) : cyclicRatio (303/100 : ℝ) t≤(22071/20000 : ℝ) := by
  have hp : 1<(303/100 : ℝ) := by norm_num
  have hi : t∈Set.Icc (221/256 : ℝ) (445/512 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound6 (887/1024 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (277340259/5000000000000 : ℝ)≤cyclicLineDeficit (303/100 : ℝ) (22071/20000 : ℝ) (887/1024 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_midpoint hp (by norm_num : 0<(221/256 : ℝ)) hi
    (L:=(45544526199/10000000000000 : ℝ)) (by norm_num)
  · intro u hu
    have bound := cyclicSlopeBound6 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have lo : (-45544526199/10000000000000 : ℝ)≤cyclicLineSlope (303/100 : ℝ) (22071/20000 : ℝ) u := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.1
    have hi : cyclicLineSlope (303/100 : ℝ) (22071/20000 : ℝ) u≤(5353531269/1250000000000 : ℝ) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.2
    exact abs_le.mpr ⟨by linarith only [lo],by linarith only [hi]⟩
  · rw [show ((221/256 : ℝ)+(445/512 : ℝ))/2=(887/1024 : ℝ) by norm_num]
    linarith only [value]

private theorem cyclicSlopeBound7 (t : ℝ) (htI : (⟨(445/512:ℚ), (7/8:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(-1208498277/2500000000000:ℚ), (20926589501/2500000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (303/100 : ℝ) (22071/20000 : ℝ) t) := by
  let p : ℝ := (303/100 : ℝ)
  have hpI : (⟨(303/100:ℚ), (303/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(303/100 : ℝ) := by norm_num
  let v0 : ℝ := (22071/20000 : ℝ)
  have h0 : (⟨(22071/20000:ℚ), (22071/20000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (22071/20000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/303:ℚ), (100/303:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(1/8:ℚ), (67/512:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(1/8:ℚ), (67/512:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(6537968917021/10000000000000:ℚ), (667243575111/1000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (445/512:ℚ) (6537968917021,6537968917024)) (right:=powerIntervalFromScaled (7/8:ℚ) (6672435751107,6672435751110)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(26537968917021/10000000000000:ℚ), (2667243575111/1000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(13800357080183/10000000000000:ℚ), (3455848965271/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26537968917021/10000000000000:ℚ) (13800357080183,13800357080186)) (right:=powerIntervalFromScaled (2667243575111/1000000000000:ℚ) (13823395861081,13823395861084)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(9175026847/5000000000000:ℚ), (21082333079/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/8:ℚ) (18350053694,18350053697)) (right:=powerIntervalFromScaled (67/512:ℚ) (21082333076,21082333079)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(9175026847/2500000000000:ℚ), (21082333079/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(40840485028287/5000000000000:ℚ), (81680970056577/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) (right:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(40858835081981/5000000000000:ℚ), (16344626944547/2000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20002965298789/10000000000000:ℚ), (4000681349683/2000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (40858835081981/5000000000000:ℚ) (20002965298789,20002965298792)) (right:=powerIntervalFromScaled (16344626944547/2000000000000:ℚ) (20003406748412,20003406748415)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(7185148774113/5000000000000:ℚ), (14370297548229/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) (right:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(22071/10000:ℚ), (22071/10000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(12071/10000:ℚ), (12071/10000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(203/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(376116863541/500000000000:ℚ), (7625640858411/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (445/512:ℚ) (7522337270820,7522337270823)) (right:=powerIntervalFromScaled (7/8:ℚ) (7625640858408,7625640858411)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(9614957338719/5000000000000:ℚ), (9647569967309/5000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13800357080183/10000000000000:ℚ) (19229914677438,19229914677441)) (right:=powerIntervalFromScaled (3455848965271/2500000000000:ℚ) (19295139934615,19295139934618)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(194928290137/500000000000:ℚ), (3965509460819/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(-67/512:ℚ), (-1/8:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (67/512 : ℝ)
  have h46 : (⟨(67/512:ℚ), (67/512:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (67/512:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(32221356823/2000000000000:ℚ), (80553392059/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (67/512:ℚ) (161106784115,161106784118)) (right:=powerIntervalFromScaled (67/512:ℚ) (161106784115,161106784118)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v52 : ℝ := v50 - v48
  have h52 : (⟨(-80553392059/5000000000000:ℚ), (-32221356823/2000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h48) (by decide +kernel) (by decide +kernel)
  have h52SignedLo : signedNormPower p (-67/512 : ℝ)=v52 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v52,v48,v36,v46,v2,v50]
  have h52Lo : (-80553392059/5000000000000 : ℝ)≤v52 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h52.1
  let v58 : ℝ := (1/8 : ℝ)
  have h58 : (⟨(1/8:ℚ), (1/8:ℚ)⟩ : RatInterval).Contains v58 := by simpa [v58,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/8:ℚ)
  let v60 : ℝ := v58 ^ v36
  have h60 : (⟨(146800429563/10000000000000:ℚ), (73400214783/5000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/8:ℚ) (146800429563,146800429566)) (right:=powerIntervalFromScaled (1/8:ℚ) (146800429563,146800429566)) h58 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v50 - v60
  have h62 : (⟨(-73400214783/5000000000000:ℚ), (-146800429563/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h60) (by decide +kernel) (by decide +kernel)
  have h62SignedHi : signedNormPower p (-1/8 : ℝ)=v62 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v62,v60,v36,v58,v2,v50]
  have h62Hi : v62≤(-146800429563/10000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h62.2
  have h44Lo : (-67/512 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(-1/8 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v70 : ℝ := signedNormPower p v44
  have h70 : (⟨(-80553392059/5000000000000:ℚ), (-146800429563/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := by
    have hl := h52Lo.trans_eq h52SignedLo.symm
    have hu := h62SignedHi.trans_le h62Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v72 : ℝ := v4 * v70
  have h72 : (⟨(-80553392059/2500000000000:ℚ), (-146800429563/5000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v28 ^ v36
  have h74 : (⟨(10213194511827/2500000000000:ℚ), (40854608292779/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (20002965298789/10000000000000:ℚ) (40852778047308,40852778047311)) (right:=powerIntervalFromScaled (4000681349683/2000000000000:ℚ) (40854608292776,40854608292779)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v72 / v74
  have h76 : (⟨(-78871886721/10000000000000:ℚ), (-35932404127/5000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h72 h74 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v34 * v42
  have h78 : (⟨(4705958780487/10000000000000:ℚ), (957353294031/2000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v0 * v76
  have h80 : (⟨(-87039070591/10000000000000:ℚ), (-19826602287/2500000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h76) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(957053037927/2000000000000:ℚ), (2436902770373/5000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 / v6
  have h84 : (⟨(2395049591371/5000000000000:ℚ), (4790099182743/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v82 - v84
  have h86 : (⟨(-1208498277/2500000000000:ℚ), (20926589501/2500000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h82 h84) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v58,v60,v62,v70,v72,v74,v76,v78,v80,v82,v84,v86,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h86

private theorem cyclicDeficitBound7 (t : ℝ) (htI : (⟨(893/1024:ℚ), (893/1024:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(332620341/5000000000000:ℚ), (332620347/5000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (303/100 : ℝ) (22071/20000 : ℝ) t) := by
  let p : ℝ := (303/100 : ℝ)
  have hpI : (⟨(303/100:ℚ), (303/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(303/100 : ℝ) := by norm_num
  let v0 : ℝ := (22071/20000 : ℝ)
  have h0 : (⟨(22071/20000:ℚ), (22071/20000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (22071/20000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/303:ℚ), (100/303:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(131/1024:ℚ), (131/1024:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(131/1024:ℚ), (131/1024:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(1320994615759/2000000000000:ℚ), (3302486539399/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (893/1024:ℚ) (6604973078795,6604973078798)) (right:=powerIntervalFromScaled (893/1024:ℚ) (6604973078795,6604973078798)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(5320994615759/2000000000000:ℚ), (13302486539399/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(3452961735697/2500000000000:ℚ), (13811846942791/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5320994615759/2000000000000:ℚ) (13811846942788,13811846942791)) (right:=powerIntervalFromScaled (13302486539399/5000000000000:ℚ) (13811846942788,13811846942791)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(9842222109/5000000000000:ℚ), (19684444221/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (131/1024:ℚ) (19684444218,19684444221)) (right:=powerIntervalFromScaled (131/1024:ℚ) (19684444218,19684444221)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(9842222109/2500000000000:ℚ), (19684444221/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(40840485028287/5000000000000:ℚ), (81680970056577/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) (right:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(8172033894501/1000000000000:ℚ), (81720338945019/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20003180896413/10000000000000:ℚ), (20003180896417/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8172033894501/1000000000000:ℚ) (20003180896413,20003180896416)) (right:=powerIntervalFromScaled (81720338945019/10000000000000:ℚ) (20003180896414,20003180896417)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(7185148774113/5000000000000:ℚ), (14370297548229/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) (right:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(22071/10000:ℚ), (22071/10000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(12071/10000:ℚ), (12071/10000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(16672280444639/10000000000000:ℚ), (4168070111161/2500000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(5518627569559/2500000000000:ℚ), (22074510278241/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-2701114916801/5000000000000:ℚ), (-675278729199/1250000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(1155/1024:ℚ), (1155/1024:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(4052171305713/2500000000000:ℚ), (2026085652857/1250000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(1350723768571/2500000000000:ℚ), (2701447537143/5000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(332620341/5000000000000:ℚ), (332620347/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip7 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (445/512 : ℝ)≤t) (hhi : t≤(7/8 : ℝ)) : cyclicRatio (303/100 : ℝ) t≤(22071/20000 : ℝ) := by
  have hp : 1<(303/100 : ℝ) := by norm_num
  have hi : t∈Set.Icc (445/512 : ℝ) (7/8 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound7 (893/1024 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (332620341/5000000000000 : ℝ)≤cyclicLineDeficit (303/100 : ℝ) (22071/20000 : ℝ) (893/1024 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_midpoint hp (by norm_num : 0<(445/512 : ℝ)) hi
    (L:=(20926589501/2500000000000 : ℝ)) (by norm_num)
  · intro u hu
    have bound := cyclicSlopeBound7 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have lo : (-1208498277/2500000000000 : ℝ)≤cyclicLineSlope (303/100 : ℝ) (22071/20000 : ℝ) u := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.1
    have hi : cyclicLineSlope (303/100 : ℝ) (22071/20000 : ℝ) u≤(20926589501/2500000000000 : ℝ) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.2
    exact abs_le.mpr ⟨by linarith only [lo],by linarith only [hi]⟩
  · rw [show ((445/512 : ℝ)+(7/8 : ℝ))/2=(893/1024 : ℝ) by norm_num]
    linarith only [value]

private theorem cyclicSlopeBound8 (t : ℝ) (htI : (⟨(7/8:ℚ), (227/256:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(2564252209/2000000000000:ℚ), (9519860963/500000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (303/100 : ℝ) (22071/20000 : ℝ) t) := by
  let p : ℝ := (303/100 : ℝ)
  have hpI : (⟨(303/100:ℚ), (303/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(303/100 : ℝ) := by norm_num
  let v0 : ℝ := (22071/20000 : ℝ)
  have h0 : (⟨(22071/20000:ℚ), (22071/20000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (22071/20000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/303:ℚ), (100/303:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(29/256:ℚ), (1/8:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(29/256:ℚ), (1/8:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(6672435751107/10000000000000:ℚ), (6946903280921/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7/8:ℚ) (6672435751107,6672435751110)) (right:=powerIntervalFromScaled (227/256:ℚ) (6946903280918,6946903280921)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(26672435751107/10000000000000:ℚ), (26946903280921/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(345584896527/250000000000:ℚ), (13870181150857/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26672435751107/10000000000000:ℚ) (13823395861080,13823395861083)) (right:=powerIntervalFromScaled (26946903280921/10000000000000:ℚ) (13870181150854,13870181150857)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(6808772807/5000000000000:ℚ), (18350053697/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (29/256:ℚ) (13617545614,13617545617)) (right:=powerIntervalFromScaled (1/8:ℚ) (18350053694,18350053697)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(6808772807/2500000000000:ℚ), (18350053697/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(40840485028287/5000000000000:ℚ), (81680970056577/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) (right:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(40854102573901/5000000000000:ℚ), (81717670163971/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20002200628901/10000000000000:ℚ), (20002965298793/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (40854102573901/5000000000000:ℚ) (20002200628901,20002200628904)) (right:=powerIntervalFromScaled (81717670163971/10000000000000:ℚ) (20002965298790,20002965298793)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(7185148774113/5000000000000:ℚ), (14370297548229/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) (right:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(22071/10000:ℚ), (22071/10000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(12071/10000:ℚ), (12071/10000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(203/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(953205107301/1250000000000:ℚ), (3917196563691/5000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7/8:ℚ) (7625640858408,7625640858411)) (right:=powerIntervalFromScaled (227/256:ℚ) (7834393127379,7834393127382)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(19295139934603/10000000000000:ℚ), (971396948167/500000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (345584896527/250000000000:ℚ) (19295139934603,19295139934606)) (right:=powerIntervalFromScaled (13870181150857/10000000000000:ℚ) (19427938963337,19427938963340)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(392508998139/1000000000000:ℚ), (4060293500817/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(-1/8:ℚ), (-29/256:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (1/8 : ℝ)
  have h46 : (⟨(1/8:ℚ), (1/8:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/8:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(146800429563/10000000000000:ℚ), (73400214783/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/8:ℚ) (146800429563,146800429566)) (right:=powerIntervalFromScaled (1/8:ℚ) (146800429563,146800429566)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v52 : ℝ := v50 - v48
  have h52 : (⟨(-73400214783/5000000000000:ℚ), (-146800429563/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h48) (by decide +kernel) (by decide +kernel)
  have h52SignedLo : signedNormPower p (-1/8 : ℝ)=v52 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v52,v48,v36,v46,v2,v50]
  have h52Lo : (-73400214783/5000000000000 : ℝ)≤v52 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h52.1
  let v58 : ℝ := (29/256 : ℝ)
  have h58 : (⟨(29/256:ℚ), (29/256:ℚ)⟩ : RatInterval).Contains v58 := by simpa [v58,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (29/256:ℚ)
  let v60 : ℝ := v58 ^ v36
  have h60 : (⟨(15026257231/1250000000000:ℚ), (120210057851/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (29/256:ℚ) (120210057848,120210057851)) (right:=powerIntervalFromScaled (29/256:ℚ) (120210057848,120210057851)) h58 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v50 - v60
  have h62 : (⟨(-120210057851/10000000000000:ℚ), (-15026257231/1250000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h60) (by decide +kernel) (by decide +kernel)
  have h62SignedHi : signedNormPower p (-29/256 : ℝ)=v62 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v62,v60,v36,v58,v2,v50]
  have h62Hi : v62≤(-15026257231/1250000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h62.2
  have h44Lo : (-1/8 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(-29/256 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v70 : ℝ := signedNormPower p v44
  have h70 : (⟨(-73400214783/5000000000000:ℚ), (-15026257231/1250000000000:ℚ)⟩ : RatInterval).Contains v70 := by
    have hl := h52Lo.trans_eq h52SignedLo.symm
    have hu := h62SignedHi.trans_le h62Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v72 : ℝ := v4 * v70
  have h72 : (⟨(-73400214783/2500000000000:ℚ), (-15026257231/625000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v28 ^ v36
  have h74 : (⟨(10212401958127/2500000000000:ℚ), (1276649313979/312500000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (20002200628901/10000000000000:ℚ) (40849607832508,40849607832511)) (right:=powerIntervalFromScaled (20002965298793/10000000000000:ℚ) (40852778047325,40852778047328)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v72 / v74
  have h76 : (⟨(-17968401333/2500000000000:ℚ), (-11770074261/2000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h72 h74 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v34 * v42
  have h78 : (⟨(947595223307/2000000000000:ℚ), (4901180284837/10000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v0 * v76
  have h80 : (⟨(-15863223433/2000000000000:ℚ), (-64944327253/10000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h76) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(1200730110947/2500000000000:ℚ), (2490248201001/5000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 / v6
  have h84 : (⟨(2395049591371/5000000000000:ℚ), (4790099182743/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v82 - v84
  have h86 : (⟨(2564252209/2000000000000:ℚ), (9519860963/500000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h82 h84) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v58,v60,v62,v70,v72,v74,v76,v78,v80,v82,v84,v86,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h86

private theorem cyclicDeficitBound8 (t : ℝ) (htI : (⟨(7/8:ℚ), (7/8:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(810369009/10000000000000:ℚ), (810369023/10000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (303/100 : ℝ) (22071/20000 : ℝ) t) := by
  let p : ℝ := (303/100 : ℝ)
  have hpI : (⟨(303/100:ℚ), (303/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(303/100 : ℝ) := by norm_num
  let v0 : ℝ := (22071/20000 : ℝ)
  have h0 : (⟨(22071/20000:ℚ), (22071/20000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (22071/20000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/303:ℚ), (100/303:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(1/8:ℚ), (1/8:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(1/8:ℚ), (1/8:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(6672435751107/10000000000000:ℚ), (667243575111/1000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7/8:ℚ) (6672435751107,6672435751110)) (right:=powerIntervalFromScaled (7/8:ℚ) (6672435751107,6672435751110)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(26672435751107/10000000000000:ℚ), (2667243575111/1000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(345584896527/250000000000:ℚ), (3455848965271/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26672435751107/10000000000000:ℚ) (13823395861080,13823395861083)) (right:=powerIntervalFromScaled (2667243575111/1000000000000:ℚ) (13823395861081,13823395861084)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(9175026847/5000000000000:ℚ), (18350053697/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/8:ℚ) (18350053694,18350053697)) (right:=powerIntervalFromScaled (1/8:ℚ) (18350053694,18350053697)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(9175026847/2500000000000:ℚ), (18350053697/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(40840485028287/5000000000000:ℚ), (81680970056577/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) (right:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(40858835081981/5000000000000:ℚ), (81717670163971/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20002965298789/10000000000000:ℚ), (20002965298793/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (40858835081981/5000000000000:ℚ) (20002965298789,20002965298792)) (right:=powerIntervalFromScaled (81717670163971/10000000000000:ℚ) (20002965298790,20002965298793)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(7185148774113/5000000000000:ℚ), (14370297548229/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) (right:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(22071/10000:ℚ), (22071/10000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(12071/10000:ℚ), (12071/10000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(16686221143909/10000000000000:ℚ), (3337244228783/2000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(11037136177739/5000000000000:ℚ), (5518568088871/2500000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-215522048463/400000000000:ℚ), (-5388051211563/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(9/8:ℚ), (9/8:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(8083292370877/5000000000000:ℚ), (8083292370879/5000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(673607697573/1250000000000:ℚ), (2694430790293/5000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(810369009/10000000000000:ℚ), (810369023/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip8 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (7/8 : ℝ)≤t) (hhi : t≤(227/256 : ℝ)) : cyclicRatio (303/100 : ℝ) t≤(22071/20000 : ℝ) := by
  have hp : 1<(303/100 : ℝ) := by norm_num
  have hi : t∈Set.Icc (7/8 : ℝ) (227/256 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound8 (7/8 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (810369009/10000000000000 : ℝ)≤cyclicLineDeficit (303/100 : ℝ) (22071/20000 : ℝ) (7/8 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_left hp (by norm_num : 0<(7/8 : ℝ)) hi
  · intro u hu
    have bound := cyclicSlopeBound8 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have sign : (2564252209/2000000000000 : ℝ)≤cyclicLineSlope (303/100 : ℝ) (22071/20000 : ℝ) u := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.1
    linarith only [sign]
  · linarith only [value]

private theorem cyclicSlopeBound9 (t : ℝ) (htI : (⟨(227/256:ℚ), (115/128:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(95790470679/10000000000000:ℚ), (17125791451/625000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (303/100 : ℝ) (22071/20000 : ℝ) t) := by
  let p : ℝ := (303/100 : ℝ)
  have hpI : (⟨(303/100:ℚ), (303/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(303/100 : ℝ) := by norm_num
  let v0 : ℝ := (22071/20000 : ℝ)
  have h0 : (⟨(22071/20000:ℚ), (22071/20000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (22071/20000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/303:ℚ), (100/303:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(13/128:ℚ), (29/256:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(13/128:ℚ), (29/256:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(3473451640459/5000000000000:ℚ), (451802121191/625000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (227/256:ℚ) (6946903280918,6946903280921)) (right:=powerIntervalFromScaled (115/128:ℚ) (7228833939053,7228833939056)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(13473451640459/5000000000000:ℚ), (1701802121191/625000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(13870181150853/10000000000000:ℚ), (3479476842029/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13473451640459/5000000000000:ℚ) (13870181150853,13870181150856)) (right:=powerIntervalFromScaled (1701802121191/625000000000:ℚ) (13917907368113,13917907368116)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(9781425453/10000000000000:ℚ), (13617545617/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13/128:ℚ) (9781425453,9781425456)) (right:=powerIntervalFromScaled (29/256:ℚ) (13617545614,13617545617)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(9781425453/5000000000000:ℚ), (13617545617/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(40840485028287/5000000000000:ℚ), (81680970056577/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) (right:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(2042513322687/250000000000:ℚ), (81708205147811/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(5000395188041/2500000000000:ℚ), (4000440125781/2000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2042513322687/250000000000:ℚ) (20001580752164,20001580752167)) (right:=powerIntervalFromScaled (81708205147811/10000000000000:ℚ) (20002200628902,20002200628905)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(7185148774113/5000000000000:ℚ), (14370297548229/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) (right:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(22071/10000:ℚ), (22071/10000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(12071/10000:ℚ), (12071/10000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(203/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(7834393127379/10000000000000:ℚ), (8046006471297/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (227/256:ℚ) (7834393127379,7834393127382)) (right:=powerIntervalFromScaled (115/128:ℚ) (8046006471294,8046006471297)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(9713969481663/5000000000000:ℚ), (9781942507193/5000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13870181150853/10000000000000:ℚ) (19427938963326,19427938963329)) (right:=powerIntervalFromScaled (3479476842029/2500000000000:ℚ) (19563885014383,19563885014386)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(500564760119/1250000000000:ℚ), (517682709839/1250000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(-29/256:ℚ), (-13/128:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (29/256 : ℝ)
  have h46 : (⟨(29/256:ℚ), (29/256:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (29/256:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(15026257231/1250000000000:ℚ), (120210057851/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (29/256:ℚ) (120210057848,120210057851)) (right:=powerIntervalFromScaled (29/256:ℚ) (120210057848,120210057851)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v52 : ℝ := v50 - v48
  have h52 : (⟨(-120210057851/10000000000000:ℚ), (-15026257231/1250000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h48) (by decide +kernel) (by decide +kernel)
  have h52SignedLo : signedNormPower p (-29/256 : ℝ)=v52 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v52,v48,v36,v46,v2,v50]
  have h52Lo : (-120210057851/10000000000000 : ℝ)≤v52 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h52.1
  let v58 : ℝ := (13/128 : ℝ)
  have h58 : (⟨(13/128:ℚ), (13/128:ℚ)⟩ : RatInterval).Contains v58 := by simpa [v58,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (13/128:ℚ)
  let v60 : ℝ := v58 ^ v36
  have h60 : (⟨(96309419857/10000000000000:ℚ), (4815470993/500000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13/128:ℚ) (96309419857,96309419860)) (right:=powerIntervalFromScaled (13/128:ℚ) (96309419857,96309419860)) h58 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v50 - v60
  have h62 : (⟨(-4815470993/500000000000:ℚ), (-96309419857/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h60) (by decide +kernel) (by decide +kernel)
  have h62SignedHi : signedNormPower p (-13/128 : ℝ)=v62 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v62,v60,v36,v58,v2,v50]
  have h62Hi : v62≤(-96309419857/10000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h62.2
  have h44Lo : (-29/256 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(-13/128 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v70 : ℝ := signedNormPower p v44
  have h70 : (⟨(-120210057851/10000000000000:ℚ), (-96309419857/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := by
    have hl := h52Lo.trans_eq h52SignedLo.symm
    have hu := h62SignedHi.trans_le h62Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v72 : ℝ := v4 * v70
  have h72 : (⟨(-120210057851/5000000000000:ℚ), (-96309419857/5000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v28 ^ v36
  have h74 : (⟨(40847038001547/10000000000000:ℚ), (2553100489533/625000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5000395188041/2500000000000:ℚ) (40847038001547,40847038001550)) (right:=powerIntervalFromScaled (4000440125781/2000000000000:ℚ) (40849607832525,40849607832528)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v72 / v74
  have h76 : (⟨(-58858641279/10000000000000:ℚ), (-47153167419/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h72 h74 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v34 * v42
  have h78 : (⟨(4833853775517/10000000000000:ℚ), (2499579196187/5000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v0 * v76
  have h80 : (⟨(-4059590849/625000000000:ℚ), (-10407175581/2000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h76) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(2442944826711/5000000000000:ℚ), (2532055922979/5000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 / v6
  have h84 : (⟨(2395049591371/5000000000000:ℚ), (4790099182743/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v82 - v84
  have h86 : (⟨(95790470679/10000000000000:ℚ), (17125791451/625000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h82 h84) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v58,v60,v62,v70,v72,v74,v76,v78,v80,v82,v84,v86,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h86

private theorem cyclicDeficitBound9 (t : ℝ) (htI : (⟨(227/256:ℚ), (227/256:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(1994768951/10000000000000:ℚ), (997384483/5000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (303/100 : ℝ) (22071/20000 : ℝ) t) := by
  let p : ℝ := (303/100 : ℝ)
  have hpI : (⟨(303/100:ℚ), (303/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(303/100 : ℝ) := by norm_num
  let v0 : ℝ := (22071/20000 : ℝ)
  have h0 : (⟨(22071/20000:ℚ), (22071/20000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (22071/20000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/303:ℚ), (100/303:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(29/256:ℚ), (29/256:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(29/256:ℚ), (29/256:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(3473451640459/5000000000000:ℚ), (6946903280921/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (227/256:ℚ) (6946903280918,6946903280921)) (right:=powerIntervalFromScaled (227/256:ℚ) (6946903280918,6946903280921)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(13473451640459/5000000000000:ℚ), (26946903280921/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(13870181150853/10000000000000:ℚ), (13870181150857/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13473451640459/5000000000000:ℚ) (13870181150853,13870181150856)) (right:=powerIntervalFromScaled (26946903280921/10000000000000:ℚ) (13870181150854,13870181150857)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(6808772807/5000000000000:ℚ), (13617545617/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (29/256:ℚ) (13617545614,13617545617)) (right:=powerIntervalFromScaled (29/256:ℚ) (13617545614,13617545617)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(6808772807/2500000000000:ℚ), (13617545617/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(40840485028287/5000000000000:ℚ), (81680970056577/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) (right:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(40854102573901/5000000000000:ℚ), (81708205147811/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20002200628901/10000000000000:ℚ), (4000440125781/2000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (40854102573901/5000000000000:ℚ) (20002200628901,20002200628904)) (right:=powerIntervalFromScaled (81708205147811/10000000000000:ℚ) (20002200628902,20002200628905)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(7185148774113/5000000000000:ℚ), (14370297548229/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) (right:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(22071/10000:ℚ), (22071/10000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(12071/10000:ℚ), (12071/10000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(8371347833597/5000000000000:ℚ), (1308023099/781250000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(22073428504023/10000000000000:ℚ), (22073428504029/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-1066146567367/2000000000000:ℚ), (-5330732836823/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(285/256:ℚ), (285/256:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(199977285217/125000000000:ℚ), (3199636563473/2000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(2666363802893/5000000000000:ℚ), (5332727605789/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(1994768951/10000000000000:ℚ), (997384483/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip9 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (227/256 : ℝ)≤t) (hhi : t≤(115/128 : ℝ)) : cyclicRatio (303/100 : ℝ) t≤(22071/20000 : ℝ) := by
  have hp : 1<(303/100 : ℝ) := by norm_num
  have hi : t∈Set.Icc (227/256 : ℝ) (115/128 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound9 (227/256 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (1994768951/10000000000000 : ℝ)≤cyclicLineDeficit (303/100 : ℝ) (22071/20000 : ℝ) (227/256 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_left hp (by norm_num : 0<(227/256 : ℝ)) hi
  · intro u hu
    have bound := cyclicSlopeBound9 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have sign : (95790470679/10000000000000 : ℝ)≤cyclicLineSlope (303/100 : ℝ) (22071/20000 : ℝ) u := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.1
    linarith only [sign]
  · linarith only [value]

private theorem cyclicSlopeBound10 (t : ℝ) (htI : (⟨(115/128:ℚ), (59/64:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(26895351547/2000000000000:ℚ), (492795973507/10000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (303/100 : ℝ) (22071/20000 : ℝ) t) := by
  let p : ℝ := (303/100 : ℝ)
  have hpI : (⟨(303/100:ℚ), (303/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(303/100 : ℝ) := by norm_num
  let v0 : ℝ := (22071/20000 : ℝ)
  have h0 : (⟨(22071/20000:ℚ), (22071/20000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (22071/20000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/303:ℚ), (100/303:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(5/64:ℚ), (13/128:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(5/64:ℚ), (13/128:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(7228833939053/10000000000000:ℚ), (3907745561171/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (115/128:ℚ) (7228833939053,7228833939056)) (right:=powerIntervalFromScaled (59/64:ℚ) (7815491122339,7815491122342)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(27228833939053/10000000000000:ℚ), (13907745561171/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(869869210507/625000000000:ℚ), (7008083842747/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (27228833939053/10000000000000:ℚ) (13917907368112,13917907368115)) (right:=powerIntervalFromScaled (13907745561171/5000000000000:ℚ) (14016167685491,14016167685494)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(2208634217/5000000000000:ℚ), (611339091/625000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/64:ℚ) (4417268434,4417268437)) (right:=powerIntervalFromScaled (13/128:ℚ) (9781425453,9781425456)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(2208634217/2500000000000:ℚ), (611339091/312500000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(40840485028287/5000000000000:ℚ), (81680970056577/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) (right:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(40844902296721/5000000000000:ℚ), (81700532907489/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(5000178473829/2500000000000:ℚ), (20001580752167/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (40844902296721/5000000000000:ℚ) (20000713895316,20000713895319)) (right:=powerIntervalFromScaled (81700532907489/10000000000000:ℚ) (20001580752164,20001580752167)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(7185148774113/5000000000000:ℚ), (14370297548229/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) (right:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(22071/10000:ℚ), (22071/10000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(12071/10000:ℚ), (12071/10000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(203/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(4023003235647/5000000000000:ℚ), (8477820878473/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (115/128:ℚ) (8046006471294,8046006471297)) (right:=powerIntervalFromScaled (59/64:ℚ) (8477820878470,8477820878473)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(19563885014371/10000000000000:ℚ), (3969057983109/2000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (869869210507/625000000000:ℚ) (19563885014371,19563885014374)) (right:=powerIntervalFromScaled (7008083842747/5000000000000:ℚ) (19845289915542,19845289915545)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(253397862463/625000000000:ℚ), (4333403550597/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(-13/128:ℚ), (-5/64:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (13/128 : ℝ)
  have h46 : (⟨(13/128:ℚ), (13/128:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (13/128:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(96309419857/10000000000000:ℚ), (4815470993/500000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13/128:ℚ) (96309419857,96309419860)) (right:=powerIntervalFromScaled (13/128:ℚ) (96309419857,96309419860)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v52 : ℝ := v50 - v48
  have h52 : (⟨(-4815470993/500000000000:ℚ), (-96309419857/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h48) (by decide +kernel) (by decide +kernel)
  have h52SignedLo : signedNormPower p (-13/128 : ℝ)=v52 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v52,v48,v36,v46,v2,v50]
  have h52Lo : (-4815470993/500000000000 : ℝ)≤v52 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h52.1
  let v58 : ℝ := (5/64 : ℝ)
  have h58 : (⟨(5/64:ℚ), (5/64:ℚ)⟩ : RatInterval).Contains v58 := by simpa [v58,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5/64:ℚ)
  let v60 : ℝ := v58 ^ v36
  have h60 : (⟨(2261641439/400000000000:ℚ), (28270517989/5000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/64:ℚ) (56541035975,56541035978)) (right:=powerIntervalFromScaled (5/64:ℚ) (56541035975,56541035978)) h58 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v50 - v60
  have h62 : (⟨(-28270517989/5000000000000:ℚ), (-2261641439/400000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h60) (by decide +kernel) (by decide +kernel)
  have h62SignedHi : signedNormPower p (-5/64 : ℝ)=v62 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v62,v60,v36,v58,v2,v50]
  have h62Hi : v62≤(-2261641439/400000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h62.2
  have h44Lo : (-13/128 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(-5/64 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v70 : ℝ := signedNormPower p v44
  have h70 : (⟨(-4815470993/500000000000:ℚ), (-2261641439/400000000000:ℚ)⟩ : RatInterval).Contains v70 := by
    have hl := h52Lo.trans_eq h52SignedLo.symm
    have hu := h62SignedHi.trans_le h62Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v72 : ℝ := v4 * v70
  have h72 : (⟨(-4815470993/250000000000:ℚ), (-2261641439/200000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v28 ^ v36
  have h74 : (⟨(4084344439953/1000000000000:ℚ), (20423519000781/5000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5000178473829/2500000000000:ℚ) (40843444399530,40843444399533)) (right:=powerIntervalFromScaled (20001580752167/10000000000000:ℚ) (40847038001559,40847038001562)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v72 / v74
  have h76 : (⟨(-5895035377/1250000000000:ℚ), (-13842138559/5000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h72 h74 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v34 * v42
  have h78 : (⟨(978804991293/2000000000000:ℚ), (2615425712963/5000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v0 * v76
  have h80 : (⟨(-52043730323/10000000000000:ℚ), (-30550984013/10000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h76) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(2462287970239/5000000000000:ℚ), (5282895156249/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 / v6
  have h84 : (⟨(2395049591371/5000000000000:ℚ), (4790099182743/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v82 - v84
  have h86 : (⟨(26895351547/2000000000000:ℚ), (492795973507/10000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h82 h84) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v58,v60,v62,v70,v72,v74,v76,v78,v80,v82,v84,v86,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h86

private theorem cyclicDeficitBound10 (t : ℝ) (htI : (⟨(115/128:ℚ), (115/128:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(2077587991/5000000000000:ℚ), (2077587997/5000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (303/100 : ℝ) (22071/20000 : ℝ) t) := by
  let p : ℝ := (303/100 : ℝ)
  have hpI : (⟨(303/100:ℚ), (303/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(303/100 : ℝ) := by norm_num
  let v0 : ℝ := (22071/20000 : ℝ)
  have h0 : (⟨(22071/20000:ℚ), (22071/20000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (22071/20000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/303:ℚ), (100/303:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(13/128:ℚ), (13/128:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(13/128:ℚ), (13/128:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(7228833939053/10000000000000:ℚ), (451802121191/625000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (115/128:ℚ) (7228833939053,7228833939056)) (right:=powerIntervalFromScaled (115/128:ℚ) (7228833939053,7228833939056)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(27228833939053/10000000000000:ℚ), (1701802121191/625000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(869869210507/625000000000:ℚ), (3479476842029/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (27228833939053/10000000000000:ℚ) (13917907368112,13917907368115)) (right:=powerIntervalFromScaled (1701802121191/625000000000:ℚ) (13917907368113,13917907368116)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(9781425453/10000000000000:ℚ), (611339091/625000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13/128:ℚ) (9781425453,9781425456)) (right:=powerIntervalFromScaled (13/128:ℚ) (9781425453,9781425456)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(9781425453/5000000000000:ℚ), (611339091/312500000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(40840485028287/5000000000000:ℚ), (81680970056577/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) (right:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(2042513322687/250000000000:ℚ), (81700532907489/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(5000395188041/2500000000000:ℚ), (20001580752167/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2042513322687/250000000000:ℚ) (20001580752164,20001580752167)) (right:=powerIntervalFromScaled (81700532907489/10000000000000:ℚ) (20001580752164,20001580752167)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(7185148774113/5000000000000:ℚ), (14370297548229/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) (right:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(22071/10000:ℚ), (22071/10000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(12071/10000:ℚ), (12071/10000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(16800305984047/10000000000000:ℚ), (16800305984053/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(441454888781/200000000000:ℚ), (11036372219527/5000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-5272438455007/10000000000000:ℚ), (-5272438454997/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(141/128:ℚ), (141/128:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(15829780892967/10000000000000:ℚ), (3957445223243/2500000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(5276593630989/10000000000000:ℚ), (5276593630991/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(2077587991/5000000000000:ℚ), (2077587997/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip10 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (115/128 : ℝ)≤t) (hhi : t≤(59/64 : ℝ)) : cyclicRatio (303/100 : ℝ) t≤(22071/20000 : ℝ) := by
  have hp : 1<(303/100 : ℝ) := by norm_num
  have hi : t∈Set.Icc (115/128 : ℝ) (59/64 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound10 (115/128 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (2077587991/5000000000000 : ℝ)≤cyclicLineDeficit (303/100 : ℝ) (22071/20000 : ℝ) (115/128 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_left hp (by norm_num : 0<(115/128 : ℝ)) hi
  · intro u hu
    have bound := cyclicSlopeBound10 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have sign : (26895351547/2000000000000 : ℝ)≤cyclicLineSlope (303/100 : ℝ) (22071/20000 : ℝ) u := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.1
    linarith only [sign]
  · linarith only [value]

private theorem cyclicSlopeBound11 (t : ℝ) (htI : (⟨(59/64:ℚ), (31/32:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(27460096493/1250000000000:ℚ), (943354310593/10000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (303/100 : ℝ) (22071/20000 : ℝ) t) := by
  let p : ℝ := (303/100 : ℝ)
  have hpI : (⟨(303/100:ℚ), (303/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(303/100 : ℝ) := by norm_num
  let v0 : ℝ := (22071/20000 : ℝ)
  have h0 : (⟨(22071/20000:ℚ), (22071/20000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (22071/20000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/303:ℚ), (100/303:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(1/32:ℚ), (5/64:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(1/32:ℚ), (5/64:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(7815491122339/10000000000000:ℚ), (4541418265457/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (59/64:ℚ) (7815491122339,7815491122342)) (right:=powerIntervalFromScaled (31/32:ℚ) (9082836530911,9082836530914)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(27815491122339/10000000000000:ℚ), (14541418265457/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(14016167685491/10000000000000:ℚ), (14223793318507/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (27815491122339/10000000000000:ℚ) (14016167685491,14016167685494)) (right:=powerIntervalFromScaled (14541418265457/5000000000000:ℚ) (14223793318504,14223793318507)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(275039813/10000000000000:ℚ), (4417268437/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/32:ℚ) (275039813,275039816)) (right:=powerIntervalFromScaled (5/64:ℚ) (4417268434,4417268437)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(275039813/5000000000000:ℚ), (4417268437/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(40840485028287/5000000000000:ℚ), (81680970056577/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) (right:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(408407600681/50000000000:ℚ), (81689804593451/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20000044451973/10000000000000:ℚ), (20000713895319/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (408407600681/50000000000:ℚ) (20000044451973,20000044451976)) (right:=powerIntervalFromScaled (81689804593451/10000000000000:ℚ) (20000713895316,20000713895319)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(7185148774113/5000000000000:ℚ), (14370297548229/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) (right:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(22071/10000:ℚ), (22071/10000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(12071/10000:ℚ), (12071/10000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(203/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(847782087847/1000000000000:ℚ), (9375831257717/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (59/64:ℚ) (8477820878470,8477820878473)) (right:=powerIntervalFromScaled (31/32:ℚ) (9375831257714,9375831257717)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(19845289915533/10000000000000:ℚ), (20446610745591/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (14016167685491/10000000000000:ℚ) (19845289915533,19845289915536)) (right:=powerIntervalFromScaled (14223793318507/10000000000000:ℚ) (20446610745588,20446610745591)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(4146320866551/10000000000000:ℚ), (2362230861233/5000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(-5/64:ℚ), (-1/32:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (5/64 : ℝ)
  have h46 : (⟨(5/64:ℚ), (5/64:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5/64:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(2261641439/400000000000:ℚ), (28270517989/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/64:ℚ) (56541035975,56541035978)) (right:=powerIntervalFromScaled (5/64:ℚ) (56541035975,56541035978)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v52 : ℝ := v50 - v48
  have h52 : (⟨(-28270517989/5000000000000:ℚ), (-2261641439/400000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h48) (by decide +kernel) (by decide +kernel)
  have h52SignedLo : signedNormPower p (-5/64 : ℝ)=v52 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v52,v48,v36,v46,v2,v50]
  have h52Lo : (-28270517989/5000000000000 : ℝ)≤v52 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h52.1
  let v58 : ℝ := (1/32 : ℝ)
  have h58 : (⟨(1/32:ℚ), (1/32:ℚ)⟩ : RatInterval).Contains v58 := by simpa [v58,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/32:ℚ)
  let v60 : ℝ := v58 ^ v36
  have h60 : (⟨(8801274047/10000000000000:ℚ), (176025481/200000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/32:ℚ) (8801274047,8801274050)) (right:=powerIntervalFromScaled (1/32:ℚ) (8801274047,8801274050)) h58 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v50 - v60
  have h62 : (⟨(-176025481/200000000000:ℚ), (-8801274047/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h60) (by decide +kernel) (by decide +kernel)
  have h62SignedHi : signedNormPower p (-1/32 : ℝ)=v62 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v62,v60,v36,v58,v2,v50]
  have h62Hi : v62≤(-8801274047/10000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h62.2
  have h44Lo : (-5/64 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(-1/32 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v70 : ℝ := signedNormPower p v44
  have h70 : (⟨(-28270517989/5000000000000:ℚ), (-8801274047/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := by
    have hl := h52Lo.trans_eq h52SignedLo.symm
    have hu := h62SignedHi.trans_le h62Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v72 : ℝ := v4 * v70
  have h72 : (⟨(-28270517989/2500000000000:ℚ), (-8801274047/5000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v28 ^ v36
  have h74 : (⟨(40840669295671/10000000000000:ℚ), (8168688879909/2000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (20000044451973/10000000000000:ℚ) (40840669295671,40840669295674)) (right:=powerIntervalFromScaled (20000713895319/10000000000000:ℚ) (40843444399542,40843444399545)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v72 / v74
  have h76 : (⟨(-5537718843/2000000000000:ℚ), (-430976093/1000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h72 h74 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v34 * v42
  have h78 : (⟨(5005023918013/10000000000000:ℚ), (5702897745189/10000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v0 * v76
  have h80 : (⟨(-15277874073/5000000000000:ℚ), (-2378018337/5000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h76) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(5009779954687/10000000000000:ℚ), (1146690698667/2000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 / v6
  have h84 : (⟨(2395049591371/5000000000000:ℚ), (4790099182743/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v82 - v84
  have h86 : (⟨(27460096493/1250000000000:ℚ), (943354310593/10000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h82 h84) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v58,v60,v62,v70,v72,v74,v76,v78,v80,v82,v84,v86,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h86

private theorem cyclicDeficitBound11 (t : ℝ) (htI : (⟨(59/64:ℚ), (59/64:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(11453875369/10000000000000:ℚ), (572693769/500000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (303/100 : ℝ) (22071/20000 : ℝ) t) := by
  let p : ℝ := (303/100 : ℝ)
  have hpI : (⟨(303/100:ℚ), (303/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(303/100 : ℝ) := by norm_num
  let v0 : ℝ := (22071/20000 : ℝ)
  have h0 : (⟨(22071/20000:ℚ), (22071/20000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (22071/20000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/303:ℚ), (100/303:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(5/64:ℚ), (5/64:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(5/64:ℚ), (5/64:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(7815491122339/10000000000000:ℚ), (3907745561171/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (59/64:ℚ) (7815491122339,7815491122342)) (right:=powerIntervalFromScaled (59/64:ℚ) (7815491122339,7815491122342)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(27815491122339/10000000000000:ℚ), (13907745561171/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(14016167685491/10000000000000:ℚ), (7008083842747/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (27815491122339/10000000000000:ℚ) (14016167685491,14016167685494)) (right:=powerIntervalFromScaled (13907745561171/5000000000000:ℚ) (14016167685491,14016167685494)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(2208634217/5000000000000:ℚ), (4417268437/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/64:ℚ) (4417268434,4417268437)) (right:=powerIntervalFromScaled (5/64:ℚ) (4417268434,4417268437)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(2208634217/2500000000000:ℚ), (4417268437/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(40840485028287/5000000000000:ℚ), (81680970056577/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) (right:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(40844902296721/5000000000000:ℚ), (81689804593451/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(5000178473829/2500000000000:ℚ), (20000713895319/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (40844902296721/5000000000000:ℚ) (20000713895316,20000713895319)) (right:=powerIntervalFromScaled (81689804593451/10000000000000:ℚ) (20000713895316,20000713895319)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(7185148774113/5000000000000:ℚ), (14370297548229/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) (right:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(22071/10000:ℚ), (22071/10000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(12071/10000:ℚ), (12071/10000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(4229729003289/2500000000000:ℚ), (422972900329/250000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(882871512767/400000000000:ℚ), (1103589390959/500000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-644108975753/1250000000000:ℚ), (-1030574361203/2000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(69/64:ℚ), (69/64:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(15492977044181/10000000000000:ℚ), (3098595408837/2000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(5164325681393/10000000000000:ℚ), (1032865136279/2000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(11453875369/10000000000000:ℚ), (572693769/500000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip11 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (59/64 : ℝ)≤t) (hhi : t≤(31/32 : ℝ)) : cyclicRatio (303/100 : ℝ) t≤(22071/20000 : ℝ) := by
  have hp : 1<(303/100 : ℝ) := by norm_num
  have hi : t∈Set.Icc (59/64 : ℝ) (31/32 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound11 (59/64 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (11453875369/10000000000000 : ℝ)≤cyclicLineDeficit (303/100 : ℝ) (22071/20000 : ℝ) (59/64 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_left hp (by norm_num : 0<(59/64 : ℝ)) hi
  · intro u hu
    have bound := cyclicSlopeBound11 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have sign : (27460096493/1250000000000 : ℝ)≤cyclicLineSlope (303/100 : ℝ) (22071/20000 : ℝ) u := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.1
    linarith only [sign]
  · linarith only [value]

private theorem cyclicSlopeBound12 (t : ℝ) (htI : (⟨(31/32:ℚ), (17/16:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(380501817589/10000000000000:ℚ), (1891477169603/10000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (303/100 : ℝ) (22071/20000 : ℝ) t) := by
  let p : ℝ := (303/100 : ℝ)
  have hpI : (⟨(303/100:ℚ), (303/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(303/100 : ℝ) := by norm_num
  let v0 : ℝ := (22071/20000 : ℝ)
  have h0 : (⟨(22071/20000:ℚ), (22071/20000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (22071/20000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/303:ℚ), (100/303:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(-1/16:ℚ), (1/32:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(0:ℚ), (1/16:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(9082836530911/10000000000000:ℚ), (24032927703/20000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (31/32:ℚ) (9082836530911,9082836530914)) (right:=powerIntervalFromScaled (17/16:ℚ) (12016463851497,12016463851500)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(29082836530911/10000000000000:ℚ), (64032927703/20000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(1777974164813/1250000000000:ℚ), (14682157849083/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (29082836530911/10000000000000:ℚ) (14223793318504,14223793318507)) (right:=powerIntervalFromScaled (64032927703/20000000000:ℚ) (14682157849080,14682157849083)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(0:ℚ), (2246551883/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (1/16:ℚ) (2246551880,2246551883)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(0:ℚ), (2246551883/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(40840485028287/5000000000000:ℚ), (81680970056577/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) (right:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(40840485028287/5000000000000:ℚ), (81685463160343/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(9999999999999/5000000000000:ℚ), (800014523287/400000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (40840485028287/5000000000000:ℚ) (19999999999998,20000000000001)) (right:=powerIntervalFromScaled (81685463160343/10000000000000:ℚ) (20000363082172,20000363082175)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(7185148774113/5000000000000:ℚ), (14370297548229/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) (right:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(22071/10000:ℚ), (22071/10000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(12071/10000:ℚ), (12071/10000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(203/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(4687915628857/5000000000000:ℚ), (5654806518353/5000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (31/32:ℚ) (9375831257714,9375831257717)) (right:=powerIntervalFromScaled (17/16:ℚ) (11309613036703,11309613036706)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(20446610745579/10000000000000:ℚ), (5451593726993/2500000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1777974164813/1250000000000:ℚ) (20446610745579,20446610745582)) (right:=powerIntervalFromScaled (14682157849083/10000000000000:ℚ) (21806374907969,21806374907972)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(1074895678131/2500000000000:ℚ), (1106257968857/2000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(-1/32:ℚ), (1/16:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (1/32 : ℝ)
  have h46 : (⟨(1/32:ℚ), (1/32:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/32:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(8801274047/10000000000000:ℚ), (176025481/200000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/32:ℚ) (8801274047,8801274050)) (right:=powerIntervalFromScaled (1/32:ℚ) (8801274047,8801274050)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v52 : ℝ := v50 - v48
  have h52 : (⟨(-176025481/200000000000:ℚ), (-8801274047/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h48) (by decide +kernel) (by decide +kernel)
  have h52SignedLo : signedNormPower p (-1/32 : ℝ)=v52 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v52,v48,v36,v46,v2,v50]
  have h52Lo : (-176025481/200000000000 : ℝ)≤v52 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h52.1
  let v58 : ℝ := (1/16 : ℝ)
  have h58 : (⟨(1/16:ℚ), (1/16:ℚ)⟩ : RatInterval).Contains v58 := by simpa [v58,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/16:ℚ)
  let v60 : ℝ := v58 ^ v36
  have h60 : (⟨(35944830101/10000000000000:ℚ), (4493103763/1250000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/16:ℚ) (35944830101,35944830104)) (right:=powerIntervalFromScaled (1/16:ℚ) (35944830101,35944830104)) h58 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h60SignedHi : signedNormPower p (1/16 : ℝ)=v60 := by
    rw [signedNormPower_of_nonneg hp (by norm_num)] <;>
      norm_num [v60,v36,v58,v2,v50]
  have h60Hi : v60≤(4493103763/1250000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h60.2
  have h44Lo : (-1/32 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(1/16 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v68 : ℝ := signedNormPower p v44
  have h68 : (⟨(-176025481/200000000000:ℚ), (4493103763/1250000000000:ℚ)⟩ : RatInterval).Contains v68 := by
    have hl := h52Lo.trans_eq h52SignedLo.symm
    have hu := h60SignedHi.trans_le h60Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v68,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v68,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v70 : ℝ := v4 * v68
  have h70 : (⟨(-176025481/100000000000:ℚ), (4493103763/625000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h68) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v28 ^ v36
  have h72 : (⟨(20420242514139/5000000000000:ℚ), (10210497532563/2500000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (9999999999999/5000000000000:ℚ) (40840485028278,40840485028281)) (right:=powerIntervalFromScaled (800014523287/400000000000:ℚ) (40841990130249,40841990130252)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v70 / v72
  have h74 : (⟨(-172402929/400000000000:ℚ), (17602548099/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h70 h72 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v34 * v42
  have h76 : (⟨(5190026292287/10000000000000:ℚ), (6676819971037/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v0 * v74
  have h78 : (⟨(-1189095327/2500000000000:ℚ), (3885058391/2000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h74) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v76 - v78
  have h80 : (⟨(1292650250083/2500000000000:ℚ), (1336315270469/2000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h76 h78) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v30 / v6
  have h82 : (⟨(2395049591371/5000000000000:ℚ), (4790099182743/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v80 - v82
  have h84 : (⟨(380501817589/10000000000000:ℚ), (1891477169603/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h80 h82) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v58,v60,v68,v70,v72,v74,v76,v78,v80,v82,v84,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h84

private theorem cyclicDeficitBound12 (t : ℝ) (htI : (⟨(31/32:ℚ), (31/32:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(9570410497/2500000000000:ℚ), (19140821/5000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (303/100 : ℝ) (22071/20000 : ℝ) t) := by
  let p : ℝ := (303/100 : ℝ)
  have hpI : (⟨(303/100:ℚ), (303/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(303/100 : ℝ) := by norm_num
  let v0 : ℝ := (22071/20000 : ℝ)
  have h0 : (⟨(22071/20000:ℚ), (22071/20000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (22071/20000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/303:ℚ), (100/303:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(1/32:ℚ), (1/32:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(1/32:ℚ), (1/32:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(9082836530911/10000000000000:ℚ), (4541418265457/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (31/32:ℚ) (9082836530911,9082836530914)) (right:=powerIntervalFromScaled (31/32:ℚ) (9082836530911,9082836530914)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(29082836530911/10000000000000:ℚ), (14541418265457/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(1777974164813/1250000000000:ℚ), (14223793318507/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (29082836530911/10000000000000:ℚ) (14223793318504,14223793318507)) (right:=powerIntervalFromScaled (14541418265457/5000000000000:ℚ) (14223793318504,14223793318507)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(275039813/10000000000000:ℚ), (34379977/1250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/32:ℚ) (275039813,275039816)) (right:=powerIntervalFromScaled (1/32:ℚ) (275039813,275039816)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(275039813/5000000000000:ℚ), (34379977/625000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(40840485028287/5000000000000:ℚ), (81680970056577/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) (right:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(408407600681/50000000000:ℚ), (81681520136209/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20000044451973/10000000000000:ℚ), (20000044451977/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (408407600681/50000000000:ℚ) (20000044451973,20000044451976)) (right:=powerIntervalFromScaled (81681520136209/10000000000000:ℚ) (20000044451974,20000044451977)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(7185148774113/5000000000000:ℚ), (14370297548229/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) (right:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(22071/10000:ℚ), (22071/10000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(12071/10000:ℚ), (12071/10000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(8584770457383/5000000000000:ℚ), (1716954091477/1000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(11035524527487/5000000000000:ℚ), (1103552452749/500000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-2450754070107/5000000000000:ℚ), (-1225377035051/2500000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(33/32:ℚ), (33/32:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(926210584163/625000000000:ℚ), (3704842336653/2500000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(2469894891101/5000000000000:ℚ), (1234947445551/2500000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(9570410497/2500000000000:ℚ), (19140821/5000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip12 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (31/32 : ℝ)≤t) (hhi : t≤(17/16 : ℝ)) : cyclicRatio (303/100 : ℝ) t≤(22071/20000 : ℝ) := by
  have hp : 1<(303/100 : ℝ) := by norm_num
  have hi : t∈Set.Icc (31/32 : ℝ) (17/16 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound12 (31/32 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (9570410497/2500000000000 : ℝ)≤cyclicLineDeficit (303/100 : ℝ) (22071/20000 : ℝ) (31/32 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_left hp (by norm_num : 0<(31/32 : ℝ)) hi
  · intro u hu
    have bound := cyclicSlopeBound12 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have sign : (380501817589/10000000000000 : ℝ)≤cyclicLineSlope (303/100 : ℝ) (22071/20000 : ℝ) u := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.1
    linarith only [sign]
  · linarith only [value]

private theorem cyclicSlopeBound13 (t : ℝ) (htI : (⟨(17/16:ℚ), (5/4:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(6192413199/200000000000:ℚ), (3897895200267/10000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (303/100 : ℝ) (22071/20000 : ℝ) t) := by
  let p : ℝ := (303/100 : ℝ)
  have hpI : (⟨(303/100:ℚ), (303/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(303/100 : ℝ) := by norm_num
  let v0 : ℝ := (22071/20000 : ℝ)
  have h0 : (⟨(22071/20000:ℚ), (22071/20000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (22071/20000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/303:ℚ), (100/303:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(-1/4:ℚ), (-1/16:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(1/16:ℚ), (1/4:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(12016463851497/10000000000000:ℚ), (19662436786969/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/16:ℚ) (12016463851497,12016463851500)) (right:=powerIntervalFromScaled (5/4:ℚ) (19662436786966,19662436786969)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(32016463851497/10000000000000:ℚ), (39662436786969/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(14682157849079/10000000000000:ℚ), (15757414095469/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (32016463851497/10000000000000:ℚ) (14682157849079,14682157849082)) (right:=powerIntervalFromScaled (39662436786969/10000000000000:ℚ) (15757414095466,15757414095469)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(56163797/250000000000:ℚ), (74942509323/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/16:ℚ) (2246551880,2246551883)) (right:=powerIntervalFromScaled (1/4:ℚ) (149885018643,149885018646)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(56163797/125000000000:ℚ), (74942509323/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(40840485028287/5000000000000:ℚ), (81680970056577/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) (right:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(40842731580167/5000000000000:ℚ), (81980740093869/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20000363082171/10000000000000:ℚ), (20024194772599/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (40842731580167/5000000000000:ℚ) (20000363082171,20000363082174)) (right:=powerIntervalFromScaled (81980740093869/10000000000000:ℚ) (20024194772596,20024194772599)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(7185148774113/5000000000000:ℚ), (14370297548229/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) (right:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(22071/10000:ℚ), (22071/10000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(12071/10000:ℚ), (12071/10000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(203/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(11309613036703/10000000000000:ℚ), (629197977183/400000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/16:ℚ) (11309613036703,11309613036706)) (right:=powerIntervalFromScaled (5/4:ℚ) (15729949429572,15729949429575)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(21806374907957/10000000000000:ℚ), (12585325405133/5000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (14682157849079/10000000000000:ℚ) (21806374907957,21806374907960)) (right:=powerIntervalFromScaled (15757414095469/10000000000000:ℚ) (25170650810263,25170650810266)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(4493174658833/10000000000000:ℚ), (721346372149/1000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(1/16:ℚ), (1/4:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (1/16 : ℝ)
  have h46 : (⟨(1/16:ℚ), (1/16:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/16:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(35944830101/10000000000000:ℚ), (4493103763/1250000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/16:ℚ) (35944830101,35944830104)) (right:=powerIntervalFromScaled (1/16:ℚ) (35944830101,35944830104)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  have h48SignedLo : signedNormPower p (1/16 : ℝ)=v48 := by
    rw [signedNormPower_of_nonneg hp (by norm_num)] <;>
      norm_num [v48,v36,v46,v2,v50]
  have h48Lo : (35944830101/10000000000000 : ℝ)≤v48 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.1
  let v56 : ℝ := (1/4 : ℝ)
  have h56 : (⟨(1/4:ℚ), (1/4:ℚ)⟩ : RatInterval).Contains v56 := by simpa [v56,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/4:ℚ)
  let v58 : ℝ := v56 ^ v36
  have h58 : (⟨(599540074577/10000000000000:ℚ), (29977003729/500000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/4:ℚ) (599540074577,599540074580)) (right:=powerIntervalFromScaled (1/4:ℚ) (599540074577,599540074580)) h56 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h58SignedHi : signedNormPower p (1/4 : ℝ)=v58 := by
    rw [signedNormPower_of_nonneg hp (by norm_num)] <;>
      norm_num [v58,v36,v56,v2,v50]
  have h58Hi : v58≤(29977003729/500000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h58.2
  have h44Lo : (1/16 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(1/4 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v66 : ℝ := signedNormPower p v44
  have h66 : (⟨(35944830101/10000000000000:ℚ), (29977003729/500000000000:ℚ)⟩ : RatInterval).Contains v66 := by
    have hl := h48Lo.trans_eq h48SignedLo.symm
    have hu := h58SignedHi.trans_le h58Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v66,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v66,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v68 : ℝ := v4 * v66
  have h68 : (⟨(35944830101/5000000000000:ℚ), (29977003729/250000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h66) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v28 ^ v36
  have h70 : (⟨(40841990130233/10000000000000:ℚ), (40940842328439/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (20000363082171/10000000000000:ℚ) (40841990130233,40841990130236)) (right:=powerIntervalFromScaled (20024194772599/10000000000000:ℚ) (40940842328436,40940842328439)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 / v70
  have h72 : (⟨(3511879879/2000000000000:ℚ), (293590039403/10000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h68 h70 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v34 * v42
  have h74 : (⟨(5423711130677/10000000000000:ℚ), (8707372058211/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v0 * v72
  have h76 : (⟨(9688837601/5000000000000:ℚ), (20249455499/625000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h72) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v74 - v76
  have h78 : (⟨(5099719842693/10000000000000:ℚ), (8687994383009/10000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h74 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v30 / v6
  have h80 : (⟨(2395049591371/5000000000000:ℚ), (4790099182743/10000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(6192413199/200000000000:ℚ), (3897895200267/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v56,v58,v66,v68,v70,v72,v74,v76,v78,v80,v82,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h82

private theorem cyclicDeficitBound13 (t : ℝ) (htI : (⟨(17/16:ℚ), (17/16:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(35537511027/2500000000000:ℚ), (71075022061/5000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (303/100 : ℝ) (22071/20000 : ℝ) t) := by
  let p : ℝ := (303/100 : ℝ)
  have hpI : (⟨(303/100:ℚ), (303/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(303/100 : ℝ) := by norm_num
  let v0 : ℝ := (22071/20000 : ℝ)
  have h0 : (⟨(22071/20000:ℚ), (22071/20000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (22071/20000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/303:ℚ), (100/303:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(-1/16:ℚ), (-1/16:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(1/16:ℚ), (1/16:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(12016463851497/10000000000000:ℚ), (24032927703/20000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/16:ℚ) (12016463851497,12016463851500)) (right:=powerIntervalFromScaled (17/16:ℚ) (12016463851497,12016463851500)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(32016463851497/10000000000000:ℚ), (64032927703/20000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(14682157849079/10000000000000:ℚ), (14682157849083/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (32016463851497/10000000000000:ℚ) (14682157849079,14682157849082)) (right:=powerIntervalFromScaled (64032927703/20000000000:ℚ) (14682157849080,14682157849083)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(56163797/250000000000:ℚ), (2246551883/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/16:ℚ) (2246551880,2246551883)) (right:=powerIntervalFromScaled (1/16:ℚ) (2246551880,2246551883)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(56163797/125000000000:ℚ), (2246551883/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(40840485028287/5000000000000:ℚ), (81680970056577/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) (right:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(40842731580167/5000000000000:ℚ), (81685463160343/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20000363082171/10000000000000:ℚ), (800014523287/400000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (40842731580167/5000000000000:ℚ) (20000363082171,20000363082174)) (right:=powerIntervalFromScaled (81685463160343/10000000000000:ℚ) (20000363082172,20000363082175)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(7185148774113/5000000000000:ℚ), (14370297548229/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) (right:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(22071/10000:ℚ), (22071/10000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(12071/10000:ℚ), (12071/10000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(17722832739623/10000000000000:ℚ), (17722832739629/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(22071400679329/10000000000000:ℚ), (4414280135867/2000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-33973187029/78125000000:ℚ), (-43485679397/100000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(15/16:ℚ), (15/16:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(13472153951461/10000000000000:ℚ), (2694430790293/2000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(224535899191/500000000000:ℚ), (2245358991911/5000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(35537511027/2500000000000:ℚ), (71075022061/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip13 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (17/16 : ℝ)≤t) (hhi : t≤(5/4 : ℝ)) : cyclicRatio (303/100 : ℝ) t≤(22071/20000 : ℝ) := by
  have hp : 1<(303/100 : ℝ) := by norm_num
  have hi : t∈Set.Icc (17/16 : ℝ) (5/4 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound13 (17/16 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (35537511027/2500000000000 : ℝ)≤cyclicLineDeficit (303/100 : ℝ) (22071/20000 : ℝ) (17/16 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_left hp (by norm_num : 0<(17/16 : ℝ)) hi
  · intro u hu
    have bound := cyclicSlopeBound13 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have sign : (6192413199/200000000000 : ℝ)≤cyclicLineSlope (303/100 : ℝ) (22071/20000 : ℝ) u := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.1
    linarith only [sign]
  · linarith only [value]

private theorem cyclicSlopeBound14 (t : ℝ) (htI : (⟨(5/4:ℚ), (23/16:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(41250982173/625000000000:ℚ), (4908438552743/10000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (303/100 : ℝ) (22071/20000 : ℝ) t) := by
  let p : ℝ := (303/100 : ℝ)
  have hpI : (⟨(303/100:ℚ), (303/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(303/100 : ℝ) := by norm_num
  let v0 : ℝ := (22071/20000 : ℝ)
  have h0 : (⟨(22071/20000:ℚ), (22071/20000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (22071/20000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/303:ℚ), (100/303:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(-7/16:ℚ), (-1/4:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(1/4:ℚ), (7/16:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(9831218393483/5000000000000:ℚ), (30029755463031/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/4:ℚ) (19662436786966,19662436786969)) (right:=powerIntervalFromScaled (23/16:ℚ) (30029755463028,30029755463031)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(19831218393483/5000000000000:ℚ), (50029755463031/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(7878707047733/5000000000000:ℚ), (4253127977873/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (19831218393483/5000000000000:ℚ) (15757414095466,15757414095469)) (right:=powerIntervalFromScaled (50029755463031/10000000000000:ℚ) (17012511911489,17012511911492)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(149885018643/10000000000000:ℚ), (204222469031/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/4:ℚ) (149885018643,149885018646)) (right:=powerIntervalFromScaled (7/16:ℚ) (816889876121,816889876124)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(149885018643/5000000000000:ℚ), (204222469031/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(40840485028287/5000000000000:ℚ), (81680970056577/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) (right:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(4099037004693/500000000000:ℚ), (3332589992353/400000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(4004838954519/2000000000000:ℚ), (10065575630371/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4099037004693/500000000000:ℚ) (20024194772595,20024194772598)) (right:=powerIntervalFromScaled (3332589992353/400000000000:ℚ) (20131151260739,20131151260742)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(7185148774113/5000000000000:ℚ), (14370297548229/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) (right:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(22071/10000:ℚ), (22071/10000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(12071/10000:ℚ), (12071/10000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(203/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(3932487357393/2500000000000:ℚ), (4178052933987/2000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/4:ℚ) (15729949429572,15729949429575)) (right:=powerIntervalFromScaled (23/16:ℚ) (20890264669932,20890264669935)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(12585325405127/5000000000000:ℚ), (14703812030619/5000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7878707047733/5000000000000:ℚ) (25170650810254,25170650810257)) (right:=powerIntervalFromScaled (4253127977873/2500000000000:ℚ) (29407624061235,29407624061238)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(10697871679/20000000000:ℚ), (4149726764599/5000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(1/4:ℚ), (7/16:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (1/4 : ℝ)
  have h46 : (⟨(1/4:ℚ), (1/4:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/4:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(599540074577/10000000000000:ℚ), (29977003729/500000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/4:ℚ) (599540074577,599540074580)) (right:=powerIntervalFromScaled (1/4:ℚ) (599540074577,599540074580)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  have h48SignedLo : signedNormPower p (1/4 : ℝ)=v48 := by
    rw [signedNormPower_of_nonneg hp (by norm_num)] <;>
      norm_num [v48,v36,v46,v2,v50]
  have h48Lo : (599540074577/10000000000000 : ℝ)≤v48 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.1
  let v56 : ℝ := (7/16 : ℝ)
  have h56 : (⟨(7/16:ℚ), (7/16:ℚ)⟩ : RatInterval).Contains v56 := by simpa [v56,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (7/16:ℚ)
  let v58 : ℝ := v56 ^ v36
  have h58 : (⟨(1867176859707/10000000000000:ℚ), (186717685971/1000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7/16:ℚ) (1867176859707,1867176859710)) (right:=powerIntervalFromScaled (7/16:ℚ) (1867176859707,1867176859710)) h56 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h58SignedHi : signedNormPower p (7/16 : ℝ)=v58 := by
    rw [signedNormPower_of_nonneg hp (by norm_num)] <;>
      norm_num [v58,v36,v56,v2,v50]
  have h58Hi : v58≤(186717685971/1000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h58.2
  have h44Lo : (1/4 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(7/16 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v66 : ℝ := signedNormPower p v44
  have h66 : (⟨(599540074577/10000000000000:ℚ), (186717685971/1000000000000:ℚ)⟩ : RatInterval).Contains v66 := by
    have hl := h48Lo.trans_eq h48SignedLo.symm
    have hu := h58SignedHi.trans_le h58Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v66,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v66,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v68 : ℝ := v4 * v66
  have h68 : (⟨(599540074577/5000000000000:ℚ), (186717685971/500000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h66) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v28 ^ v36
  have h70 : (⟨(2047042116421/500000000000:ℚ), (41385983707407/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4004838954519/2000000000000:ℚ) (40940842328420,40940842328423)) (right:=powerIntervalFromScaled (10065575630371/5000000000000:ℚ) (41385983707404,41385983707407)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 / v70
  have h72 : (⟨(72432744237/2500000000000:ℚ), (912134071269/10000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h68 h70 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v34 * v42
  have h74 : (⟨(322835022593/500000000000:ℚ), (2003654071019/2000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v0 * v72
  have h76 : (⟨(31973261961/1000000000000:ℚ), (1006585554349/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h72) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v74 - v76
  have h78 : (⟨(5450114897511/10000000000000:ℚ), (1939707547097/2000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h74 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v30 / v6
  have h80 : (⟨(2395049591371/5000000000000:ℚ), (4790099182743/10000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(41250982173/625000000000:ℚ), (4908438552743/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v56,v58,v66,v68,v70,v72,v74,v76,v78,v80,v82,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h82

private theorem cyclicDeficitBound14 (t : ℝ) (htI : (⟨(5/4:ℚ), (5/4:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(515648800391/10000000000000:ℚ), (257824400201/5000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (303/100 : ℝ) (22071/20000 : ℝ) t) := by
  let p : ℝ := (303/100 : ℝ)
  have hpI : (⟨(303/100:ℚ), (303/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(303/100 : ℝ) := by norm_num
  let v0 : ℝ := (22071/20000 : ℝ)
  have h0 : (⟨(22071/20000:ℚ), (22071/20000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (22071/20000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/303:ℚ), (100/303:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(-1/4:ℚ), (-1/4:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(1/4:ℚ), (1/4:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(9831218393483/5000000000000:ℚ), (19662436786969/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/4:ℚ) (19662436786966,19662436786969)) (right:=powerIntervalFromScaled (5/4:ℚ) (19662436786966,19662436786969)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(19831218393483/5000000000000:ℚ), (39662436786969/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(7878707047733/5000000000000:ℚ), (15757414095469/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (19831218393483/5000000000000:ℚ) (15757414095466,15757414095469)) (right:=powerIntervalFromScaled (39662436786969/10000000000000:ℚ) (15757414095466,15757414095469)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(149885018643/10000000000000:ℚ), (74942509323/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/4:ℚ) (149885018643,149885018646)) (right:=powerIntervalFromScaled (1/4:ℚ) (149885018643,149885018646)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(149885018643/5000000000000:ℚ), (74942509323/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(40840485028287/5000000000000:ℚ), (81680970056577/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) (right:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(4099037004693/500000000000:ℚ), (81980740093869/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(4004838954519/2000000000000:ℚ), (20024194772599/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4099037004693/500000000000:ℚ) (20024194772595,20024194772598)) (right:=powerIntervalFromScaled (81980740093869/10000000000000:ℚ) (20024194772596,20024194772599)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(7185148774113/5000000000000:ℚ), (14370297548229/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) (right:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(22071/10000:ℚ), (22071/10000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(12071/10000:ℚ), (12071/10000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(19020774554637/10000000000000:ℚ), (19020774554641/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(22097700141297/10000000000000:ℚ), (11048850070651/5000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-615385117333/2000000000000:ℚ), (-96153924583/312500000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(3/4:ℚ), (3/4:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(10777723161169/10000000000000:ℚ), (2694430790293/2500000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(224535899191/625000000000:ℚ), (1796287193529/5000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(515648800391/10000000000000:ℚ), (257824400201/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip14 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (5/4 : ℝ)≤t) (hhi : t≤(23/16 : ℝ)) : cyclicRatio (303/100 : ℝ) t≤(22071/20000 : ℝ) := by
  have hp : 1<(303/100 : ℝ) := by norm_num
  have hi : t∈Set.Icc (5/4 : ℝ) (23/16 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound14 (5/4 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (515648800391/10000000000000 : ℝ)≤cyclicLineDeficit (303/100 : ℝ) (22071/20000 : ℝ) (5/4 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_left hp (by norm_num : 0<(5/4 : ℝ)) hi
  · intro u hu
    have bound := cyclicSlopeBound14 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have sign : (41250982173/625000000000 : ℝ)≤cyclicLineSlope (303/100 : ℝ) (22071/20000 : ℝ) u := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.1
    linarith only [sign]
  · linarith only [value]

private theorem cyclicSlopeBound15 (t : ℝ) (htI : (⟨(23/16:ℚ), (13/8:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(461771630979/10000000000000:ℚ), (5236874110771/10000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (303/100 : ℝ) (22071/20000 : ℝ) t) := by
  let p : ℝ := (303/100 : ℝ)
  have hpI : (⟨(303/100:ℚ), (303/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(303/100 : ℝ) := by norm_num
  let v0 : ℝ := (22071/20000 : ℝ)
  have h0 : (⟨(22071/20000:ℚ), (22071/20000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (22071/20000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/303:ℚ), (100/303:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(-5/8:ℚ), (-7/16:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(7/16:ℚ), (5/8:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(7507438865757/2500000000000:ℚ), (4353972652639/1000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (23/16:ℚ) (30029755463028,30029755463031)) (right:=powerIntervalFromScaled (13/8:ℚ) (43539726526387,43539726526390)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(12507438865757/2500000000000:ℚ), (6353972652639/1000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(265820498617/156250000000:ℚ), (1150565859417/625000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12507438865757/2500000000000:ℚ) (17012511911488,17012511911491)) (right:=powerIntervalFromScaled (6353972652639/1000000000000:ℚ) (18409053750669,18409053750672)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(816889876121/10000000000000:ℚ), (601805927787/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7/16:ℚ) (816889876121,816889876124)) (right:=powerIntervalFromScaled (5/8:ℚ) (2407223711145,2407223711148)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(816889876121/5000000000000:ℚ), (601805927787/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(40840485028287/5000000000000:ℚ), (81680970056577/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) (right:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(5207171863051/625000000000:ℚ), (86495417478873/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20131151260739/10000000000000:ℚ), (5095404370669/2500000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5207171863051/625000000000:ℚ) (20131151260739,20131151260742)) (right:=powerIntervalFromScaled (86495417478873/10000000000000:ℚ) (20381617482673,20381617482676)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(7185148774113/5000000000000:ℚ), (14370297548229/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) (right:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(22071/10000:ℚ), (22071/10000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(12071/10000:ℚ), (12071/10000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(203/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(5222566167483/2500000000000:ℚ), (5358735572479/2000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (23/16:ℚ) (20890264669932,20890264669935)) (right:=powerIntervalFromScaled (13/8:ℚ) (26793677862392,26793677862395)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(29407624061221/10000000000000:ℚ), (3451547667087/1000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (265820498617/156250000000:ℚ) (29407624061221,29407624061224)) (right:=powerIntervalFromScaled (1150565859417/625000000000:ℚ) (34515476670867,34515476670870)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(37827712893/62500000000:ℚ), (455556657801/500000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(7/16:ℚ), (5/8:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (7/16 : ℝ)
  have h46 : (⟨(7/16:ℚ), (7/16:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (7/16:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(1867176859707/10000000000000:ℚ), (186717685971/1000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7/16:ℚ) (1867176859707,1867176859710)) (right:=powerIntervalFromScaled (7/16:ℚ) (1867176859707,1867176859710)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  have h48SignedLo : signedNormPower p (7/16 : ℝ)=v48 := by
    rw [signedNormPower_of_nonneg hp (by norm_num)] <;>
      norm_num [v48,v36,v46,v2,v50]
  have h48Lo : (1867176859707/10000000000000 : ℝ)≤v48 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.1
  let v56 : ℝ := (5/8 : ℝ)
  have h56 : (⟨(5/8:ℚ), (5/8:ℚ)⟩ : RatInterval).Contains v56 := by simpa [v56,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5/8:ℚ)
  let v58 : ℝ := v56 ^ v36
  have h58 : (⟨(1925778968917/5000000000000:ℚ), (3851557937837/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/8:ℚ) (3851557937834,3851557937837)) (right:=powerIntervalFromScaled (5/8:ℚ) (3851557937834,3851557937837)) h56 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h58SignedHi : signedNormPower p (5/8 : ℝ)=v58 := by
    rw [signedNormPower_of_nonneg hp (by norm_num)] <;>
      norm_num [v58,v36,v56,v2,v50]
  have h58Hi : v58≤(3851557937837/10000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h58.2
  have h44Lo : (7/16 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(5/8 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v66 : ℝ := signedNormPower p v44
  have h66 : (⟨(1867176859707/10000000000000:ℚ), (3851557937837/10000000000000:ℚ)⟩ : RatInterval).Contains v66 := by
    have hl := h48Lo.trans_eq h48SignedLo.symm
    have hu := h58SignedHi.trans_le h58Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v66,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v66,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v68 : ℝ := v4 * v66
  have h68 : (⟨(1867176859707/5000000000000:ℚ), (3851557937837/5000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h66) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v28 ^ v36
  have h70 : (⟨(41385983707391/10000000000000:ℚ), (42437955452953/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (20131151260739/10000000000000:ℚ) (41385983707391,41385983707394)) (right:=powerIntervalFromScaled (5095404370669/2500000000000:ℚ) (42437955452950,42437955452953)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 / v70
  have h72 : (⟨(7039648691/80000000000:ℚ), (1861286161551/10000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h68 h70 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v34 * v42
  have h74 : (⟨(3652946578651/5000000000000:ℚ), (1374756104079/1250000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v0 * v72
  have h76 : (⟨(971075539119/10000000000000:ℚ), (102701117179/500000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h72) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v74 - v76
  have h78 : (⟨(2625935406861/5000000000000:ℚ), (10026973293513/10000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h74 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v30 / v6
  have h80 : (⟨(2395049591371/5000000000000:ℚ), (4790099182743/10000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(461771630979/10000000000000:ℚ), (5236874110771/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v56,v58,v66,v68,v70,v72,v74,v76,v78,v80,v82,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h82

private theorem cyclicDeficitBound15 (t : ℝ) (htI : (⟨(23/16:ℚ), (23/16:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(1014501944857/10000000000000:ℚ), (1014501944867/10000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (303/100 : ℝ) (22071/20000 : ℝ) t) := by
  let p : ℝ := (303/100 : ℝ)
  have hpI : (⟨(303/100:ℚ), (303/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(303/100 : ℝ) := by norm_num
  let v0 : ℝ := (22071/20000 : ℝ)
  have h0 : (⟨(22071/20000:ℚ), (22071/20000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (22071/20000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/303:ℚ), (100/303:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(-7/16:ℚ), (-7/16:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(7/16:ℚ), (7/16:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(7507438865757/2500000000000:ℚ), (30029755463031/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (23/16:ℚ) (30029755463028,30029755463031)) (right:=powerIntervalFromScaled (23/16:ℚ) (30029755463028,30029755463031)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(12507438865757/2500000000000:ℚ), (50029755463031/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(265820498617/156250000000:ℚ), (4253127977873/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12507438865757/2500000000000:ℚ) (17012511911488,17012511911491)) (right:=powerIntervalFromScaled (50029755463031/10000000000000:ℚ) (17012511911489,17012511911492)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(816889876121/10000000000000:ℚ), (204222469031/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7/16:ℚ) (816889876121,816889876124)) (right:=powerIntervalFromScaled (7/16:ℚ) (816889876121,816889876124)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(816889876121/5000000000000:ℚ), (204222469031/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(40840485028287/5000000000000:ℚ), (81680970056577/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) (right:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(5207171863051/625000000000:ℚ), (3332589992353/400000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20131151260739/10000000000000:ℚ), (10065575630371/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5207171863051/625000000000:ℚ) (20131151260739,20131151260742)) (right:=powerIntervalFromScaled (3332589992353/400000000000:ℚ) (20131151260739,20131151260742)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(7185148774113/5000000000000:ℚ), (14370297548229/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) (right:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(22071/10000:ℚ), (22071/10000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(12071/10000:ℚ), (12071/10000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(20535803128357/10000000000000:ℚ), (10267901564181/5000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(5553932993447/2500000000000:ℚ), (694241624181/312500000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-335985769087/2000000000000:ℚ), (-839964422713/5000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(9/16:ℚ), (9/16:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(8083292370877/10000000000000:ℚ), (8083292370879/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(673607697573/2500000000000:ℚ), (2694430790293/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(1014501944857/10000000000000:ℚ), (1014501944867/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip15 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (23/16 : ℝ)≤t) (hhi : t≤(13/8 : ℝ)) : cyclicRatio (303/100 : ℝ) t≤(22071/20000 : ℝ) := by
  have hp : 1<(303/100 : ℝ) := by norm_num
  have hi : t∈Set.Icc (23/16 : ℝ) (13/8 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound15 (23/16 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (1014501944857/10000000000000 : ℝ)≤cyclicLineDeficit (303/100 : ℝ) (22071/20000 : ℝ) (23/16 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_left hp (by norm_num : 0<(23/16 : ℝ)) hi
  · intro u hu
    have bound := cyclicSlopeBound15 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have sign : (461771630979/10000000000000 : ℝ)≤cyclicLineSlope (303/100 : ℝ) (22071/20000 : ℝ) u := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.1
    linarith only [sign]
  · linarith only [value]

private theorem cyclicSlopeBound16 (t : ℝ) (htI : (⟨(13/8:ℚ), (2:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(-3152409263881/10000000000000:ℚ), (307821725589/400000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (303/100 : ℝ) (22071/20000 : ℝ) t) := by
  let p : ℝ := (303/100 : ℝ)
  have hpI : (⟨(303/100:ℚ), (303/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(303/100 : ℝ) := by norm_num
  let v0 : ℝ := (22071/20000 : ℝ)
  have h0 : (⟨(22071/20000:ℚ), (22071/20000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (22071/20000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/303:ℚ), (100/303:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(-1:ℚ), (-5/8:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(5/8:ℚ), (1:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(43539726526387/10000000000000:ℚ), (81680970056577/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13/8:ℚ) (43539726526387,43539726526390)) (right:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(63539726526387/10000000000000:ℚ), (101680970056577/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(4602263437667/2500000000000:ℚ), (2687400229477/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (63539726526387/10000000000000:ℚ) (18409053750668,18409053750671)) (right:=powerIntervalFromScaled (101680970056577/10000000000000:ℚ) (21499201835813,21499201835816)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(481444742229/2000000000000:ℚ), (5000000000001/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/8:ℚ) (2407223711145,2407223711148)) (right:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(481444742229/1000000000000:ℚ), (5000000000001/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(40840485028287/5000000000000:ℚ), (81680970056577/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) (right:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(5405963592429/625000000000:ℚ), (101680970056581/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20381617482673/10000000000000:ℚ), (2687400229477/1250000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5405963592429/625000000000:ℚ) (20381617482673,20381617482676)) (right:=powerIntervalFromScaled (101680970056581/10000000000000:ℚ) (21499201835813,21499201835816)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(7185148774113/5000000000000:ℚ), (14370297548229/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) (right:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(22071/10000:ℚ), (22071/10000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(12071/10000:ℚ), (12071/10000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(203/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(3349209732799/1250000000000:ℚ), (40840485028289/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13/8:ℚ) (26793677862392,26793677862395)) (right:=powerIntervalFromScaled (2:ℚ) (40840485028286,40840485028289)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(8628869167713/2500000000000:ℚ), (23647615114533/5000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4602263437667/2500000000000:ℚ) (34515476670852,34515476670855)) (right:=powerIntervalFromScaled (2687400229477/1250000000000:ℚ) (47295230229063,47295230229066)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(5665196623977/10000000000000:ℚ), (2366502738337/2000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(5/8:ℚ), (1:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (5/8 : ℝ)
  have h46 : (⟨(5/8:ℚ), (5/8:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5/8:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(1925778968917/5000000000000:ℚ), (3851557937837/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/8:ℚ) (3851557937834,3851557937837)) (right:=powerIntervalFromScaled (5/8:ℚ) (3851557937834,3851557937837)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  have h48SignedLo : signedNormPower p (5/8 : ℝ)=v48 := by
    rw [signedNormPower_of_nonneg hp (by norm_num)] <;>
      norm_num [v48,v36,v46,v2,v50]
  have h48Lo : (1925778968917/5000000000000 : ℝ)≤v48 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.1
  let v56 : ℝ := v2 ^ v36
  have h56 : (⟨(9999999999999/10000000000000:ℚ), (5000000000001/5000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) (right:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) h2 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h56SignedHi : signedNormPower p (1 : ℝ)=v56 := by
    rw [signedNormPower_of_nonneg hp (by norm_num)] <;>
      norm_num [v56,v36,v2,v50]
  have h56Hi : v56≤(5000000000001/5000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h56.2
  have h44Lo : (5/8 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(1 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v64 : ℝ := signedNormPower p v44
  have h64 : (⟨(1925778968917/5000000000000:ℚ), (5000000000001/5000000000000:ℚ)⟩ : RatInterval).Contains v64 := by
    have hl := h48Lo.trans_eq h48SignedLo.symm
    have hu := h56SignedHi.trans_le h56Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v64,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v64,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v66 : ℝ := v4 * v64
  have h66 : (⟨(1925778968917/2500000000000:ℚ), (5000000000001/2500000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v28 ^ v36
  have h68 : (⟨(42437955452937/10000000000000:ℚ), (23647615114533/5000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (20381617482673/10000000000000:ℚ) (42437955452937,42437955452940)) (right:=powerIntervalFromScaled (2687400229477/1250000000000:ℚ) (47295230229063,47295230229066)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v66 / v68
  have h70 : (⟨(1628729966713/10000000000000:ℚ), (4712762381351/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h68 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v34 * v42
  have h72 : (⟨(3419229422401/5000000000000:ℚ), (14283027277233/10000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v0 * v70
  have h74 : (⟨(898692477383/5000000000000:ℚ), (260038446297/500000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h70) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v72 - v74
  have h76 : (⟨(818844959431/5000000000000:ℚ), (12485642322467/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h72 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v30 / v6
  have h78 : (⟨(2395049591371/5000000000000:ℚ), (4790099182743/10000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v76 - v78
  have h80 : (⟨(-3152409263881/10000000000000:ℚ), (307821725589/400000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h76 h78) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v56,v64,v66,v68,v70,v72,v74,v76,v78,v80,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h80

private theorem cyclicDeficitBound16 (t : ℝ) (htI : (⟨(29/16:ℚ), (29/16:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(976400845497/5000000000000:ℚ), (488200422751/2500000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (303/100 : ℝ) (22071/20000 : ℝ) t) := by
  let p : ℝ := (303/100 : ℝ)
  have hpI : (⟨(303/100:ℚ), (303/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(303/100 : ℝ) := by norm_num
  let v0 : ℝ := (22071/20000 : ℝ)
  have h0 : (⟨(22071/20000:ℚ), (22071/20000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (22071/20000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/303:ℚ), (100/303:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(-13/16:ℚ), (-13/16:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(13/16:ℚ), (13/16:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(12123063552181/2000000000000:ℚ), (15153829440227/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (29/16:ℚ) (60615317760905,60615317760908)) (right:=powerIntervalFromScaled (29/16:ℚ) (60615317760905,60615317760908)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(16123063552181/2000000000000:ℚ), (20153829440227/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(4978376312821/2500000000000:ℚ), (19913505251287/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (16123063552181/2000000000000:ℚ) (19913505251284,19913505251287)) (right:=powerIntervalFromScaled (20153829440227/2500000000000:ℚ) (19913505251284,19913505251287)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(1066092297783/2000000000000:ℚ), (2665230744459/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13/16:ℚ) (5330461488915,5330461488918)) (right:=powerIntervalFromScaled (13/16:ℚ) (5330461488915,5330461488918)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(1066092297783/1000000000000:ℚ), (2665230744459/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(40840485028287/5000000000000:ℚ), (81680970056577/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) (right:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(23085473258601/2500000000000:ℚ), (92341893034413/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20826364092783/10000000000000:ℚ), (10413182046393/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (23085473258601/2500000000000:ℚ) (20826364092783,20826364092786)) (right:=powerIntervalFromScaled (92341893034413/10000000000000:ℚ) (20826364092783,20826364092786)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(7185148774113/5000000000000:ℚ), (14370297548229/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) (right:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(22071/10000:ℚ), (22071/10000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(12071/10000:ℚ), (12071/10000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(3004699023603/1250000000000:ℚ), (24037592188829/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(2298293409459/1000000000000:ℚ), (11491467047297/5000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(105465809423/1000000000000:ℚ), (1054658094239/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(3/16:ℚ), (3/16:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(673607697573/2500000000000:ℚ), (2694430790293/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(224535899191/2500000000000:ℚ), (179628719353/2000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(976400845497/5000000000000:ℚ), (488200422751/2500000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip16 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (13/8 : ℝ)≤t) (hhi : t≤(2 : ℝ)) : cyclicRatio (303/100 : ℝ) t≤(22071/20000 : ℝ) := by
  have hp : 1<(303/100 : ℝ) := by norm_num
  have hi : t∈Set.Icc (13/8 : ℝ) (2 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound16 (29/16 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (976400845497/5000000000000 : ℝ)≤cyclicLineDeficit (303/100 : ℝ) (22071/20000 : ℝ) (29/16 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_midpoint hp (by norm_num : 0<(13/8 : ℝ)) hi
    (L:=(307821725589/400000000000 : ℝ)) (by norm_num)
  · intro u hu
    have bound := cyclicSlopeBound16 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have lo : (-3152409263881/10000000000000 : ℝ)≤cyclicLineSlope (303/100 : ℝ) (22071/20000 : ℝ) u := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.1
    have hi : cyclicLineSlope (303/100 : ℝ) (22071/20000 : ℝ) u≤(307821725589/400000000000 : ℝ) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.2
    exact abs_le.mpr ⟨by linarith only [lo],by linarith only [hi]⟩
  · rw [show ((13/8 : ℝ)+(2 : ℝ))/2=(29/16 : ℝ) by norm_num]
    linarith only [value]

private theorem capAt300CellNoncyclic151d50To303d100 : cyclicConstant (303/100 : ℝ)≤(22071/20000 : ℝ) := by
  refine HlawkaSchatten.DiagonalCutoff4.cyclicConstant_upper_of_ratios
    (p:=(303/100 : ℝ)) (K:=(22071/20000 : ℝ)) (by norm_num) ?_
  intro t ht
  by_cases h0 : t≤(11/16 : ℝ)
  · exact cyclicDerivativeStrip0 t ht (by linarith only [ht.1]) h0
  by_cases h1 : t≤(25/32 : ℝ)
  · exact cyclicDerivativeStrip1 t ht (by linarith only [h0]) h1
  by_cases h2 : t≤(53/64 : ℝ)
  · exact cyclicDerivativeStrip2 t ht (by linarith only [h1]) h2
  by_cases h3 : t≤(109/128 : ℝ)
  · exact cyclicDerivativeStrip3 t ht (by linarith only [h2]) h3
  by_cases h4 : t≤(439/512 : ℝ)
  · exact cyclicDerivativeStrip4 t ht (by linarith only [h3]) h4
  by_cases h5 : t≤(221/256 : ℝ)
  · exact cyclicDerivativeStrip5 t ht (by linarith only [h4]) h5
  by_cases h6 : t≤(445/512 : ℝ)
  · exact cyclicDerivativeStrip6 t ht (by linarith only [h5]) h6
  by_cases h7 : t≤(7/8 : ℝ)
  · exact cyclicDerivativeStrip7 t ht (by linarith only [h6]) h7
  by_cases h8 : t≤(227/256 : ℝ)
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

theorem cyclicConstant_derivative_upper_300_cellNoncyclic151d50To303d100 {q : ℝ} (hq : 1<q) (hU : q≤(303/100 : ℝ)) :
    cyclicConstant q≤(22071/20000 : ℝ) :=
  (HlawkaSchatten.MiddlePrimal.cyclicConstant_monotone_exponent hq hU).trans capAt300CellNoncyclic151d50To303d100

end HlawkaSchatten.DiagonalConstruction
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.Threshold
open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false

theorem stationary300_inputs_noncyclic151d50to303d100_by_row_floor {p κ : ℝ} {P : PairSignMatrix}
    {orders : Fin 3 → Fin 3 → Fin 3} {signs : Fin 3 → Fin 3 → Bool}
    (hL : (151/50 : ℝ)≤p) (hU : p≤(303/100 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ) → ℝ) 1)
    (hκ : κ≤cyclicConstant p) (failure : GlobalPairFailure p (cyclicConstant p) κ P)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000) (pairOrbitRow P) orders signs) :
    OrderedChart p (22001/20000 : ℝ) (1250271/500000 : ℝ) (173761/250000 : ℝ) (pairOrbitRow P) orders signs ∧
    (∀ i : Fin 3, (27/1000:ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i)) ∧
    PairMinimumGradientContext p (cyclicConstant p) κ P ∧
    (⟨(1105225000000000000000/1255557108228237831351:ℚ), (22001/24002:ℚ)⟩ : RatInterval).Contains (κ/(2*cyclicConstant p-1)) ∧
    (⟨(10000/12071:ℚ), (10000/12001:ℚ)⟩ : RatInterval).Contains (1/(2*cyclicConstant p-1)) := by
  have hp : 1<p := by linarith only [hL]
  have wideL : (3:ℝ)≤p := (by norm_num : (3:ℝ)≤(151/50 : ℝ)).trans hL
  have wideU : p≤31/10 := hU.trans (by norm_num)
  have floor (i : Fin 3) : (27/1000 : ℝ) * lpNorm p (pair (pairOrbitRow P) i) ≤
      lpNorm p (pairOrbitRow P i) :=
    (mul_le_mul_of_nonneg_right (by norm_num) (lpNorm_nonneg p _)).trans
      (Hlawka290.bridge_stationary_row_floor wideL wideU failure ordered i)
  have scalar := affine_scalar_bandLower300Noncyclic151d50To303d100 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have kLower := kBound.le
  have fixed := orderedChart_for_certified_frame (d:=(173761/250000 : ℝ)) hp (hk.trans_le kLower).le kLower
    hq₀ hq₁ envelope (by norm_num) main ordered failure.negative
  rw [show (3:ℝ)*(416757/500000 : ℝ)=(1250271/500000 : ℝ) by norm_num] at fixed
  have hA : (1250271/500000 : ℝ)<3 := by norm_num
  have context := pairMinimumGradientContext_of_chart hp hk (hk.trans_le kLower) hA fixed
    failure.negative failure.cost failure.minimum
  have sumEq := fixed.raw.sum
  rw [Fin.sum_univ_three] at sumEq
  have total : lpNorm p (pairOrbitTotal P)≤(416757/500000 : ℝ)*
      (lpNorm p (pairOrbitRow P 0)+lpNorm p (pairOrbitRow P 1)+lpNorm p (pairOrbitRow P 2)) := by
    rw [sumEq,←pairOrbit_total_eq]
    linarith only [fixed.raw.total_cap]
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(303/100 : ℝ))≤(2609557210059/2500000000000 : ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(303/100 : ℝ)=(64100/1641957 : ℝ) by norm_num]
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(2609557210059/2500000000000:ℚ)) (p:=(64100/1641957:ℚ)) ⟨3, 2, 1⟩ ⟨2609557210059, 2500000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have κLower := pairOrbitMultiplier_lower_of_band (r:=(5419/2000 : ℝ)) (b:=(303/100 : ℝ))
    (by norm_num) (by linarith only [hL]) hU ordinary hk.le kLower hq₀.le
    comparison P failure.mass failure.cost total
  have upper := cyclicConstant_derivative_upper_300_cellNoncyclic151d50To303d100 hp hU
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
    (hL : (151/50 : ℝ)≤p) (hU : p≤(303/100 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ) → ℝ) 1)
    (hκ : κ≤cyclicConstant p) (failure : GlobalPairFailure p (cyclicConstant p) κ P)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000) (pairOrbitRow P) orders signs) :
    OrderedChart p (22001/20000 : ℝ) (1250271/500000 : ℝ) (173761/250000 : ℝ) (pairOrbitRow P) orders signs ∧
    (∀ i : Fin 3, (27/1000:ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i)) ∧
    PairMinimumGradientContext p (cyclicConstant p) κ P ∧
    (⟨(1105225000000000000000/1255557108228237831351:ℚ), (22001/24002:ℚ)⟩ : RatInterval).Contains (κ/(2*cyclicConstant p-1)) ∧
    (⟨(10000/12071:ℚ), (10000/12001:ℚ)⟩ : RatInterval).Contains (1/(2*cyclicConstant p-1)) :=
  stationary300_inputs_noncyclic151d50to303d100_by_row_floor hL hU ordinary hκ failure ordered

#print axioms solution
